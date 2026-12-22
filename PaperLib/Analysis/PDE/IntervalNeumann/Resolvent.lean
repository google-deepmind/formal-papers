/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# One-Dimensional Neumann Helmholtz Green's Kernel and Classical `C²` Resolvent

Constructs the explicit Green's kernel `PDE.intervalNeumannKernel` and classical integral resolvent
`PDE.intervalNeumannResolvent` for `-d²/dx² + I` on `[0, L]` (`0 < L`) with homogeneous Neumann
boundary conditions `u'(0) = u'(L) = 0`, establishes classical `C²([0, L])` regularity, endpoint
Neumann derivative vanishing, the differential identity `u - u'' = f` on `(0, L)` (with two-sided
`[0, L]` second-derivative continuity), uniform `L^∞` and first-derivative bounds, and classical
uniqueness of the boundary-value problem.

## Main declarations

* `PDE.intervalNeumannKernel`, `PDE.intervalIntegral_intervalNeumannKernel`:
  explicit Neumann Green's kernel on `[0, L]` and exact unit mass identity.
* `PDE.intervalNeumannResolvent`, `PDE.intervalNeumannResolventDeriv`:
  integral resolvent and its explicit first-derivative kernel representation on `[0, L]`.
* `PDE.continuous_intervalNeumannResolvent`, `PDE.differentiable_intervalNeumannResolvent`,
  `PDE.continuousOn_intervalNeumannResolventDeriv`, `PDE.contDiffOn_intervalNeumannResolvent`,
  `PDE.hasDerivAt_intervalNeumannResolvent`, `PDE.deriv_intervalNeumannResolvent`,
  `PDE.deriv_intervalNeumannResolvent_zero`, `PDE.deriv_intervalNeumannResolvent_right`,
  `PDE.hasDerivWithinAt_intervalNeumannResolvent_zero`,
  `PDE.hasDerivWithinAt_intervalNeumannResolvent_right`,
  `PDE.hasDerivWithinAt_intervalNeumannResolventDeriv_Icc`,
  `PDE.hasDerivAt_intervalNeumannResolventDeriv`,
  `PDE.sub_deriv_deriv_intervalNeumannResolvent`, `PDE.abs_intervalNeumannResolventDeriv_le`:
  classical `C²([0, L])` regularity, endpoint Neumann derivative vanishing, differential identity
  `u - u'' = g`, and uniform gradient bound.
* `PDE.eq_intervalNeumannResolvent_of_ode`, `PDE.intervalNeumannResolvent_const`,
  `PDE.intervalNeumannResolvent_cos_mode`, `PDE.intervalNeumannResolvent_boundary_counterexample`:
  classical uniqueness, explicit constant/cosine evaluations, and boundary-condition necessity.

## References

* Subrata Dey, S Ghorai, Malay Banerjee, *Analytical detection of stationary and dynamic
  patterns in a prey-predator model with reproductive Allee effect in prey growth*,
  arXiv:2302.02582 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace PDE

open MeasureTheory Filter Metric Real Set Topology intervalIntegral
open scoped Interval

/-! ### Private hyperbolic, calculus, and maximum-principle helpers -/

section Helpers

private lemma hasDerivAt_cosh_sub (L x : ℝ) :
    HasDerivAt (fun s ↦ cosh (L - s)) (-sinh (L - x)) x :=
  ((hasDerivAt_cosh (L - x)).comp x
    (by simpa using (hasDerivAt_id x).const_sub L)).congr_deriv (by ring)

private lemma hasDerivAt_sinh_sub (L x : ℝ) :
    HasDerivAt (fun s ↦ sinh (L - s)) (-cosh (L - x)) x :=
  ((hasDerivAt_sinh (L - x)).comp x
    (by simpa using (hasDerivAt_id x).const_sub L)).congr_deriv (by ring)

private lemma two_mul_sinh_mul_sinh_sub (L x : ℝ) :
    2 * sinh x * sinh (L - x) = cosh L - cosh (2 * x - L) := by
  rw [sinh_eq, sinh_eq, cosh_eq, cosh_eq]
  have h1 : exp x * exp (L - x) = exp L := by rw [← exp_add]; congr 1; ring
  have h2 : exp (-x) * exp (-(L - x)) = exp (-L) := by rw [← exp_add]; congr 1; ring
  have h3 : exp x * exp (-(L - x)) = exp (2 * x - L) := by rw [← exp_add]; congr 1; ring
  have h4 : exp (-x) * exp (L - x) = exp (-(2 * x - L)) := by rw [← exp_add]; congr 1; ring
  nlinarith

private lemma cosh_sub_mul_sinh_add_cosh_mul_sinh_sub (L x : ℝ) :
    cosh (L - x) * sinh x + cosh x * sinh (L - x) = sinh L := by
  have h := sinh_add x (L - x)
  rw [show x + (L - x) = L by ring] at h
  linarith

private lemma hasDerivAt_split_combo {a b f₁ f₂ : ℝ → ℝ} {a' b' I₀ x : ℝ}
    (ha : HasDerivAt a a' x) (hb : HasDerivAt b b' x)
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    HasDerivAt
      (fun y ↦ a y * (∫ s in (0 : ℝ)..y, f₁ s) + b y * (I₀ - ∫ s in (0 : ℝ)..y, f₂ s))
      (a' * (∫ s in (0 : ℝ)..x, f₁ s) + a x * f₁ x +
        (b' * (I₀ - ∫ s in (0 : ℝ)..x, f₂ s) + b x * (-f₂ x))) x :=
  (ha.mul (intervalIntegral.integral_hasDerivAt_right (hf₁.intervalIntegrable 0 x)
    (hf₁.stronglyMeasurableAtFilter volume (𝓝 x)) hf₁.continuousAt)).add
  (hb.mul ((intervalIntegral.integral_hasDerivAt_right (hf₂.intervalIntegrable 0 x)
    (hf₂.stronglyMeasurableAtFilter volume (𝓝 x)) hf₂.continuousAt).const_sub I₀))

private lemma continuous_IccExtend_of_continuousOn {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) : Continuous (fun s : ℝ ↦ g (max 0 (min L s))) :=
  hg.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) fun _ ↦
    ⟨le_max_left _ _, max_le hL (min_le_left _ _)⟩

private lemma nonpos_of_helmholtz_homogeneous {L : ℝ} (hL : 0 < L) {z : ℝ → ℝ}
    (hz_cont : ContinuousOn z (Icc 0 L))
    (hz_diff : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ z x)
    (hz_diff2 : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv z) x)
    (hz_ode : ∀ x ∈ Ioo 0 L, deriv (deriv z) x = z x)
    (hz_zero : HasDerivWithinAt z 0 (Ici 0) 0)
    (hz_L : HasDerivWithinAt z 0 (Iic L) L) :
    ∀ x ∈ Icc 0 L, z x ≤ 0 := by
  intro x₀ hx₀
  by_contra hx₀_pos
  push Not at hx₀_pos
  obtain ⟨xM, hxM, hxM_max⟩ := isCompact_Icc.exists_isMaxOn ⟨x₀, hx₀⟩ hz_cont
  have hzM_pos : 0 < z xM := lt_of_lt_of_le hx₀_pos (hxM_max hx₀)
  set m : ℝ := L / 2
  set ε : ℝ := min (z xM / (2 * L ^ 2)) (z xM / 5)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  let q : ℝ → ℝ := fun y ↦ ε * (y - m) ^ 2
  let φ : ℝ → ℝ := fun y ↦ z y - q y
  have hq_deriv : ∀ y : ℝ, HasDerivAt q (2 * ε * (y - m)) y := fun y ↦ by
    have hm : HasDerivAt (fun t : ℝ ↦ t - m) 1 y := (hasDerivAt_id y).sub_const m
    exact ((hm.fun_pow 2).const_mul ε).congr_deriv (by ring)
  have hφ_cont : ContinuousOn φ (Icc 0 L) :=
    hz_cont.sub (fun y _ ↦ (hq_deriv y).continuousAt.continuousWithinAt)
  obtain ⟨x₁, hx₁, hx₁_max⟩ := isCompact_Icc.exists_isMaxOn ⟨xM, hxM⟩ hφ_cont
  have hqM_le : q xM ≤ z xM / 8 := by
    have hsq : (xM - m) ^ 2 ≤ L ^ 2 / 4 := by
      dsimp only [m]; nlinarith [hxM.1, hxM.2]
    have hε1 : ε ≤ z xM / (2 * L ^ 2) := min_le_left _ _
    have hL_ne : L ≠ 0 := hL.ne'
    calc ε * (xM - m) ^ 2
        ≤ (z xM / (2 * L ^ 2)) * (L ^ 2 / 4) :=
          mul_le_mul hε1 hsq (sq_nonneg _) (by positivity)
      _ = z xM / 8 := by field_simp; ring
  have hzx₁_gt : z xM / 2 < z x₁ := by
    have h1 : φ xM ≤ φ x₁ := hx₁_max hxM
    have hq1 : 0 ≤ q x₁ := mul_nonneg hε_pos.le (sq_nonneg _)
    dsimp only [φ] at h1; linarith
  have hx₁_ne_zero : x₁ ≠ 0 := by
    rintro rfl
    have hloc : IsLocalMaxOn φ (Ici 0) 0 :=
      Filter.Eventually.mono (Icc_mem_nhdsGE hL) fun y hy ↦ hx₁_max hy
    have hd : HasDerivWithinAt φ (ε * L) (Ici 0) 0 := by
      convert hz_zero.sub (hq_deriv 0).hasDerivWithinAt using 1; dsimp only [m]; ring
    linarith [hloc.hasDerivWithinAt_Ici_nonpos hd, mul_pos hε_pos hL]
  have hx₁_ne_L : x₁ ≠ L := by
    intro hx₁L; rw [hx₁L] at hx₁_max
    have hloc : IsLocalMaxOn φ (Iic L) L :=
      Filter.Eventually.mono (Icc_mem_nhdsLE hL) fun y hy ↦ hx₁_max hy
    have hd : HasDerivWithinAt φ (-(ε * L)) (Iic L) L := by
      convert hz_L.sub (hq_deriv L).hasDerivWithinAt using 1; dsimp only [m]; ring
    linarith [hloc.hasDerivWithinAt_Iic_nonneg hd, mul_pos hε_pos hL]
  have hx₁_Ioo : x₁ ∈ Ioo 0 L :=
    ⟨lt_of_le_of_ne hx₁.1 hx₁_ne_zero.symm, lt_of_le_of_ne hx₁.2 hx₁_ne_L⟩
  have hφ_loc : IsLocalMax φ x₁ :=
    Filter.Eventually.mono (Icc_mem_nhds hx₁_Ioo.1 hx₁_Ioo.2) fun y hy ↦ hx₁_max hy
  have hφ_contAt : ContinuousAt φ x₁ :=
    (hz_diff x₁ hx₁_Ioo).continuousAt.sub (hq_deriv x₁).continuousAt
  have hd2_nonpos : deriv (deriv φ) x₁ ≤ 0 :=
    TauCeti.deriv_deriv_nonpos_of_isLocalMax hφ_contAt hφ_loc
  have hd1_ev : deriv φ =ᶠ[𝓝 x₁] fun y ↦ deriv z y - 2 * ε * (y - m) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx₁_Ioo] with y hy
    exact ((hz_diff y hy).hasDerivAt.sub (hq_deriv y)).deriv
  have hd2_at : HasDerivAt (deriv φ) (deriv (deriv z) x₁ - 2 * ε) x₁ := by
    have hlin : HasDerivAt (fun y ↦ 2 * ε * (y - m)) (2 * ε) x₁ := by
      simpa using ((hasDerivAt_id x₁).sub_const m).const_mul (2 * ε)
    exact ((hz_diff2 x₁ hx₁_Ioo).hasDerivAt.sub hlin).congr_of_eventuallyEq hd1_ev
  rw [hd2_at.deriv, hz_ode x₁ hx₁_Ioo] at hd2_nonpos
  have hε2 : ε ≤ z xM / 5 := min_le_right _ _
  linarith

end Helpers

/-! ### Section 1: Explicit Green's Kernel on `[0, L]` -/

section Kernel

/-- Explicit Neumann Green's kernel for `-d²/dx² + I` on `[0, L]` (`0 < L`):
`K_L(x, s) = (sinh L)⁻¹ * cosh (min x s) * cosh (L - max x s)`. -/
def intervalNeumannKernel (L x s : ℝ) : ℝ :=
  (sinh L)⁻¹ * cosh (min x s) * cosh (L - max x s)

/-- Unfolding formula for `intervalNeumannKernel`. -/
theorem intervalNeumannKernel_def (L x s : ℝ) :
    intervalNeumannKernel L x s = (sinh L)⁻¹ * cosh (min x s) * cosh (L - max x s) := by rfl

/-- Symmetry of `intervalNeumannKernel` in `(x, s)`. -/
theorem intervalNeumannKernel_symm (L x s : ℝ) :
    intervalNeumannKernel L x s = intervalNeumannKernel L s x := by
  simp only [intervalNeumannKernel_def, min_comm, max_comm]

/-- Piecewise formula for `intervalNeumannKernel` when `x ≤ s`. -/
theorem intervalNeumannKernel_of_le {L x s : ℝ} (h : x ≤ s) :
    intervalNeumannKernel L x s = (sinh L)⁻¹ * cosh x * cosh (L - s) := by
  simp only [intervalNeumannKernel_def, min_eq_left h, max_eq_right h]

/-- Piecewise formula for `intervalNeumannKernel` when `s ≤ x`. -/
theorem intervalNeumannKernel_of_ge {L x s : ℝ} (h : s ≤ x) :
    intervalNeumannKernel L x s = (sinh L)⁻¹ * cosh s * cosh (L - x) := by
  simp only [intervalNeumannKernel_def, min_eq_right h, max_eq_left h]

/-- Strict positivity of `intervalNeumannKernel` for `0 < L`. -/
theorem intervalNeumannKernel_pos {L : ℝ} (hL : 0 < L) (x s : ℝ) :
    0 < intervalNeumannKernel L x s := by
  rw [intervalNeumannKernel_def]
  exact mul_pos (mul_pos (inv_pos.mpr (sinh_pos_iff.mpr hL)) (cosh_pos _)) (cosh_pos _)

/-- Nonnegativity of `intervalNeumannKernel` for `0 ≤ L`. -/
theorem intervalNeumannKernel_nonneg {L : ℝ} (hL : 0 ≤ L) (x s : ℝ) :
    0 ≤ intervalNeumannKernel L x s := by
  rcases hL.eq_or_lt with rfl | hpos
  · simp [intervalNeumannKernel_def, sinh_zero]
  · exact (intervalNeumannKernel_pos hpos x s).le

/-- Continuity of `s ↦ intervalNeumannKernel L x s`. -/
theorem continuous_intervalNeumannKernel_right (L x : ℝ) :
    Continuous (intervalNeumannKernel L x) := by unfold intervalNeumannKernel; fun_prop

/-- Joint continuity of `(x, s) ↦ intervalNeumannKernel L x s`. -/
theorem continuous_intervalNeumannKernel_uncurry (L : ℝ) :
    Continuous (fun p : ℝ × ℝ ↦ intervalNeumannKernel L p.1 p.2) := by
  unfold intervalNeumannKernel; fun_prop

/-- Exact unit mass of the Green's kernel on `[0, L]` for `0 < L` and `x ∈ [0, L]`:
`∫ s in (0 : ℝ)..L, intervalNeumannKernel L x s = 1`. -/
theorem intervalIntegral_intervalNeumannKernel {L x : ℝ} (hL : 0 < L) (hx : x ∈ Icc 0 L) :
    ∫ s in (0 : ℝ)..L, intervalNeumannKernel L x s = 1 := by
  have hcont := continuous_intervalNeumannKernel_right L x
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 x) (hcont.intervalIntegrable x L)]
  have hleft : ∫ s in (0 : ℝ)..x, intervalNeumannKernel L x s =
      (sinh L)⁻¹ * cosh (L - x) * sinh x := by
    have hcongr : ∫ s in (0 : ℝ)..x, intervalNeumannKernel L x s =
        ∫ s in (0 : ℝ)..x, ((sinh L)⁻¹ * cosh (L - x)) * cosh s :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [intervalNeumannKernel_of_ge (Set.uIcc_of_le hx.1 ▸ hs).2]; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_sinh s)
        (continuous_cosh.intervalIntegrable 0 x), sinh_zero, sub_zero]
  have hright : ∫ s in x..L, intervalNeumannKernel L x s =
      (sinh L)⁻¹ * cosh x * sinh (L - x) := by
    have hcongr : ∫ s in x..L, intervalNeumannKernel L x s =
        ∫ s in x..L, ((sinh L)⁻¹ * cosh x) * cosh (L - s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [intervalNeumannKernel_of_le (Set.uIcc_of_le hx.2 ▸ hs).1]
    have hcosh : ∫ s in x..L, cosh (L - s) = sinh (L - x) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ ↦ (hasDerivAt_sinh_sub L s).neg.congr_deriv (neg_neg _))
        ((continuous_cosh.comp (continuous_const.sub continuous_id)).intervalIntegrable x L)]
      simp
    rw [hcongr, intervalIntegral.integral_const_mul, hcosh]
  rw [hleft, hright, show (sinh L)⁻¹ * cosh (L - x) * sinh x + (sinh L)⁻¹ * cosh x * sinh (L - x) =
      (sinh L)⁻¹ * (cosh (L - x) * sinh x + cosh x * sinh (L - x)) by ring,
    cosh_sub_mul_sinh_add_cosh_mul_sinh_sub, inv_mul_cancel₀ (sinh_pos_iff.mpr hL).ne']

end Kernel

/-! ### Section 2: Classical `C²` Integral Resolvent, Neumann BCs, and Uniqueness -/

section IntegralResolvent

/-- Integral Neumann resolvent `(-d²/dx² + I)⁻¹` on `[0, L]`:
`intervalNeumannResolvent L g x = ∫ s in (0 : ℝ)..L, intervalNeumannKernel L x s * g s`. -/
def intervalNeumannResolvent (L : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..L, intervalNeumannKernel L x s * g s

/-- Unfolding formula for `intervalNeumannResolvent`. -/
theorem intervalNeumannResolvent_def (L : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    intervalNeumannResolvent L g x =
      ∫ s in (0 : ℝ)..L, intervalNeumannKernel L x s * g s := by rfl

@[simp]
theorem intervalNeumannResolvent_zero (L x : ℝ) : intervalNeumannResolvent L 0 x = 0 := by
  simp [intervalNeumannResolvent_def]

/-- Additivity of `intervalNeumannResolvent` for interval-integrable sources on `[0, L]`. -/
theorem intervalNeumannResolvent_add {L : ℝ} {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ volume 0 L) (hg₂ : IntervalIntegrable g₂ volume 0 L) (x : ℝ) :
    intervalNeumannResolvent L (g₁ + g₂) x =
      intervalNeumannResolvent L g₁ x + intervalNeumannResolvent L g₂ x := by
  have h1 := hg₁.continuousOn_mul (continuous_intervalNeumannKernel_right L x).continuousOn
  have h2 := hg₂.continuousOn_mul (continuous_intervalNeumannKernel_right L x).continuousOn
  simp only [intervalNeumannResolvent_def, Pi.add_apply, mul_add]
  exact intervalIntegral.integral_add h1 h2

/-- Homogeneous scalar multiplication for `intervalNeumannResolvent`. -/
theorem intervalNeumannResolvent_smul (L c : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    intervalNeumannResolvent L (c • g) x = c * intervalNeumannResolvent L g x := by
  simp only [intervalNeumannResolvent_def, Pi.smul_apply, smul_eq_mul,
    show ∀ s, intervalNeumannKernel L x s * (c * g s) =
      c * (intervalNeumannKernel L x s * g s) from fun s ↦ by ring]
  exact intervalIntegral.integral_const_mul c _

/-- Pointwise nonnegativity of `intervalNeumannResolvent L g` when `0 ≤ L` and `g ≥ 0` on
`[0, L]`. -/
theorem intervalNeumannResolvent_nonneg {L : ℝ} (hL : 0 ≤ L) {g : ℝ → ℝ}
    (hg : ∀ s ∈ Icc 0 L, 0 ≤ g s) (x : ℝ) : 0 ≤ intervalNeumannResolvent L g x :=
  intervalIntegral.integral_nonneg hL fun s hs ↦
    mul_nonneg (intervalNeumannKernel_nonneg hL x s) (hg s hs)

/-- Pointwise monotonicity of `intervalNeumannResolvent L` for interval-integrable sources when
`0 ≤ L`. -/
theorem intervalNeumannResolvent_mono {L : ℝ} (hL : 0 ≤ L) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : IntervalIntegrable g₁ volume 0 L) (hg₂ : IntervalIntegrable g₂ volume 0 L)
    (hle : ∀ s ∈ Icc 0 L, g₁ s ≤ g₂ s) (x : ℝ) :
    intervalNeumannResolvent L g₁ x ≤ intervalNeumannResolvent L g₂ x :=
  intervalIntegral.integral_mono_on hL
    (hg₁.continuousOn_mul (continuous_intervalNeumannKernel_right L x).continuousOn)
    (hg₂.continuousOn_mul (continuous_intervalNeumannKernel_right L x).continuousOn) fun s hs ↦
    mul_le_mul_of_nonneg_left (hle s hs) (intervalNeumannKernel_nonneg hL x s)

/-- Strict positivity of `intervalNeumannResolvent L g x` everywhere on `ℝ` when `0 < L`, `g` is
continuous and nonnegative on `[0, L]`, and `g s₀ > 0` at some `s₀ ∈ [0, L]`. -/
theorem intervalNeumannResolvent_pos {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc 0 L)) (hg_nonneg : ∀ s ∈ Icc 0 L, 0 ≤ g s)
    (hg_pos : ∃ s₀ ∈ Icc 0 L, 0 < g s₀) (x : ℝ) :
    0 < intervalNeumannResolvent L g x := by
  obtain ⟨s₀, hs₀, hgs₀⟩ := hg_pos
  have hcont : ContinuousOn (fun s ↦ intervalNeumannKernel L x s * g s) (Icc 0 L) :=
    (continuous_intervalNeumannKernel_right L x).continuousOn.mul hg_cont
  have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hL
    continuousOn_const hcont
    (fun s hs ↦ mul_nonneg (intervalNeumannKernel_nonneg hL.le x s)
      (hg_nonneg s (Ioc_subset_Icc_self hs)))
    ⟨s₀, hs₀, mul_pos (intervalNeumannKernel_pos hL x s₀) hgs₀⟩
  simpa only [intervalIntegral.integral_zero, intervalNeumannResolvent_def] using hlt

/-- Uniform `L^∞` bound for `intervalNeumannResolvent`:
if `0 < L`, `x ∈ [0, L]`, `g` is interval-integrable on `[0, L]`, and `|g s| ≤ M` on `[0, L]`,
then `|intervalNeumannResolvent L g x| ≤ M`. -/
theorem abs_intervalNeumannResolvent_le {L M x : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hx : x ∈ Icc 0 L) (hg : IntervalIntegrable g volume 0 L)
    (hg_bdd : ∀ s ∈ Icc 0 L, |g s| ≤ M) :
    |intervalNeumannResolvent L g x| ≤ M := by
  have hint := hg.continuousOn_mul (continuous_intervalNeumannKernel_right L x).continuousOn
  have hM : IntervalIntegrable (fun s ↦ M * intervalNeumannKernel L x s) volume 0 L :=
    ((continuous_intervalNeumannKernel_right L x).const_mul M).intervalIntegrable 0 L
  rw [intervalNeumannResolvent_def]
  calc |∫ s in (0 : ℝ)..L, intervalNeumannKernel L x s * g s|
      ≤ ∫ s in (0 : ℝ)..L, |intervalNeumannKernel L x s * g s| :=
        intervalIntegral.abs_integral_le_integral_abs hL.le
    _ ≤ ∫ s in (0 : ℝ)..L, M * intervalNeumannKernel L x s :=
        intervalIntegral.integral_mono_on hL.le hint.abs hM fun s hs ↦ by
          rw [abs_mul, abs_of_nonneg (intervalNeumannKernel_nonneg hL.le x s)]
          nlinarith [intervalNeumannKernel_nonneg hL.le x s, hg_bdd s hs]
    _ = M := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral_intervalNeumannKernel hL hx, mul_one]

/-- Explicit first derivative of `intervalNeumannResolvent L g` on `[0, L]`. -/
def intervalNeumannResolventDeriv (L : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(sinh L)⁻¹ * sinh (L - x) * (∫ s in (0 : ℝ)..x, cosh s * g s) +
    (sinh L)⁻¹ * sinh x * (∫ s in x..L, cosh (L - s) * g s)

/-- Unfolding formula for `intervalNeumannResolventDeriv`. -/
theorem intervalNeumannResolventDeriv_def (L : ℝ) (g : ℝ → ℝ) (x : ℝ) :
    intervalNeumannResolventDeriv L g x =
      -(sinh L)⁻¹ * sinh (L - x) * (∫ s in (0 : ℝ)..x, cosh s * g s) +
        (sinh L)⁻¹ * sinh x * (∫ s in x..L, cosh (L - s) * g s) := by rfl

@[simp]
theorem intervalNeumannResolventDeriv_zero (L : ℝ) (g : ℝ → ℝ) :
    intervalNeumannResolventDeriv L g 0 = 0 := by simp [intervalNeumannResolventDeriv_def]

@[simp]
theorem intervalNeumannResolventDeriv_right (L : ℝ) (g : ℝ → ℝ) :
    intervalNeumannResolventDeriv L g L = 0 := by simp [intervalNeumannResolventDeriv_def]

private lemma intervalNeumannResolvent_eq_clamp {L : ℝ} (hL : 0 ≤ L) (g : ℝ → ℝ) :
    intervalNeumannResolvent L g = intervalNeumannResolvent L (fun s ↦ g (max 0 (min L s))) := by
  ext x
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hL] at hs; dsimp only; rw [min_eq_right hs.2, max_eq_right hs.1]

private lemma intervalNeumannResolventDeriv_eqOn_clamp (L : ℝ) (g : ℝ → ℝ) :
    EqOn (intervalNeumannResolventDeriv L g)
      (intervalNeumannResolventDeriv L (fun s ↦ g (max 0 (min L s)))) (Icc 0 L) := by
  intro x hx
  rw [intervalNeumannResolventDeriv_def, intervalNeumannResolventDeriv_def]
  have h1 : ∫ s in (0 : ℝ)..x, cosh s * g s =
      ∫ s in (0 : ℝ)..x, cosh s * g (max 0 (min L s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.1] at hs; rw [min_eq_right (hs.2.trans hx.2), max_eq_right hs.1]
  have h2 : ∫ s in x..L, cosh (L - s) * g s =
      ∫ s in x..L, cosh (L - s) * g (max 0 (min L s)) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hx.2] at hs; rw [min_eq_right hs.2, max_eq_right (hx.1.trans hs.1)]
  rw [h1, h2]

private def intervalNeumannSplit (L : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  (sinh L)⁻¹ * cosh (L - y) * (∫ s in (0 : ℝ)..y, cosh s * g s) +
    (sinh L)⁻¹ * cosh y *
      ((∫ s in (0 : ℝ)..L, cosh (L - s) * g s) - ∫ s in (0 : ℝ)..y, cosh (L - s) * g s)

private lemma intervalNeumannResolvent_eq_split {L x : ℝ} {g : ℝ → ℝ}
    (hg : Continuous g) (hx : x ∈ Icc 0 L) :
    intervalNeumannResolvent L g x = intervalNeumannSplit L g x := by
  have hk_int : Continuous fun s ↦ intervalNeumannKernel L x s * g s :=
    (continuous_intervalNeumannKernel_right L x).mul hg
  have h1_int : Continuous fun s ↦ cosh (L - s) * g s := by fun_prop
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hk_int.intervalIntegrable 0 x) (hk_int.intervalIntegrable x L)
  have hL_part : ∫ s in (0 : ℝ)..x, intervalNeumannKernel L x s * g s =
      (sinh L)⁻¹ * cosh (L - x) * ∫ s in (0 : ℝ)..x, cosh s * g s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [intervalNeumannKernel_of_ge (Set.uIcc_of_le hx.1 ▸ hs).2]; ring
  have hR_part : ∫ s in x..L, intervalNeumannKernel L x s * g s =
      (sinh L)⁻¹ * cosh x * ∫ s in x..L, cosh (L - s) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [intervalNeumannKernel_of_le (Set.uIcc_of_le hx.2 ▸ hs).1]; ring
  have htail := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (h1_int.intervalIntegrable 0 x) (h1_int.intervalIntegrable x L)
  rw [intervalNeumannResolvent_def, ← hsplit, hL_part, hR_part, intervalNeumannSplit, show
    ∫ s in x..L, cosh (L - s) * g s =
      (∫ s in (0 : ℝ)..L, cosh (L - s) * g s) - ∫ s in (0 : ℝ)..x, cosh (L - s) * g s by
    linarith]

private lemma intervalNeumannResolvent_eq_left {L x : ℝ} (hL : 0 ≤ L) (g : ℝ → ℝ) (hx : x ≤ 0) :
    intervalNeumannResolvent L g x =
      (sinh L)⁻¹ * (∫ s in (0 : ℝ)..L, cosh (L - s) * g s) * cosh x := by
  rw [intervalNeumannResolvent_def, mul_right_comm, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hL] at hs; rw [intervalNeumannKernel_of_le (hx.trans hs.1)]; ring

private lemma intervalNeumannResolvent_eq_right {L x : ℝ} (hL : 0 ≤ L) (g : ℝ → ℝ) (hx : L ≤ x) :
    intervalNeumannResolvent L g x =
      (sinh L)⁻¹ * (∫ s in (0 : ℝ)..L, cosh s * g s) * cosh (L - x) := by
  rw [intervalNeumannResolvent_def, mul_right_comm, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun s hs ↦ by
    rw [uIcc_of_le hL] at hs; rw [intervalNeumannKernel_of_ge (hs.2.trans hx)]; ring

private lemma hasDerivAt_intervalNeumannSplit {L : ℝ} {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (intervalNeumannSplit L g) (intervalNeumannResolventDeriv L g x) x := by
  set I₀ : ℝ := ∫ s in (0 : ℝ)..L, cosh (L - s) * g s
  have h1_int : Continuous fun s ↦ cosh (L - s) * g s := by fun_prop
  have htail : (∫ s in x..L, cosh (L - s) * g s) =
      I₀ - ∫ s in (0 : ℝ)..x, cosh (L - s) * g s := by
    have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (h1_int.intervalIntegrable 0 x) (h1_int.intervalIntegrable x L)
    dsimp only [I₀]; linarith
  have hA : HasDerivAt (fun y ↦ (sinh L)⁻¹ * cosh (L - y))
      (-(sinh L)⁻¹ * sinh (L - x)) x := by
    convert (hasDerivAt_cosh_sub L x).const_mul (sinh L)⁻¹ using 1; ring
  have hd := hasDerivAt_split_combo (I₀ := I₀) hA ((hasDerivAt_cosh x).const_mul (sinh L)⁻¹)
    (by fun_prop : Continuous fun s ↦ cosh s * g s) h1_int
  refine hd.congr_deriv ?_
  rw [intervalNeumannResolventDeriv_def, htail]; ring

private lemma hasDerivAt_intervalNeumannResolventDeriv_of_continuous_all {L : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ} (hg : Continuous g) (x : ℝ) :
    HasDerivAt (intervalNeumannResolventDeriv L g) (intervalNeumannSplit L g x - g x) x := by
  set I₀ : ℝ := ∫ s in (0 : ℝ)..L, cosh (L - s) * g s
  have h1_int : Continuous fun s ↦ cosh (L - s) * g s := by fun_prop
  have htail : ∀ y, (∫ s in y..L, cosh (L - s) * g s) =
      I₀ - ∫ s in (0 : ℝ)..y, cosh (L - s) * g s := fun y ↦ by
    have ha := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (h1_int.intervalIntegrable 0 y) (h1_int.intervalIntegrable y L)
    dsimp only [I₀]; linarith
  have hA : HasDerivAt (fun y ↦ -(sinh L)⁻¹ * sinh (L - y)) ((sinh L)⁻¹ * cosh (L - x)) x := by
    convert (hasDerivAt_sinh_sub L x).const_mul (-(sinh L)⁻¹) using 1; ring
  have hcomb := hasDerivAt_split_combo (I₀ := I₀) hA ((hasDerivAt_sinh x).const_mul (sinh L)⁻¹)
    (by fun_prop : Continuous fun s ↦ cosh s * g s) h1_int
  have hsin : (sinh L)⁻¹ * sinh (L - x) * cosh x + (sinh L)⁻¹ * sinh x * cosh (L - x) = 1 := by
    rw [show (sinh L)⁻¹ * sinh (L - x) * cosh x + (sinh L)⁻¹ * sinh x * cosh (L - x) =
      (sinh L)⁻¹ * (cosh (L - x) * sinh x + cosh x * sinh (L - x)) by ring,
      cosh_sub_mul_sinh_add_cosh_mul_sinh_sub, inv_mul_cancel₀ (sinh_pos_iff.mpr hL).ne']
  have hval : (sinh L)⁻¹ * cosh (L - x) * (∫ s in (0 : ℝ)..x, cosh s * g s) +
      -(sinh L)⁻¹ * sinh (L - x) * (cosh x * g x) +
      ((sinh L)⁻¹ * cosh x * (I₀ - ∫ s in (0 : ℝ)..x, cosh (L - s) * g s) +
        (sinh L)⁻¹ * sinh x * -(cosh (L - x) * g x)) = intervalNeumannSplit L g x - g x := by
    rw [intervalNeumannSplit]
    calc _ = ((sinh L)⁻¹ * cosh (L - x) * (∫ s in (0 : ℝ)..x, cosh s * g s) +
          (sinh L)⁻¹ * cosh x * (I₀ - ∫ s in (0 : ℝ)..x, cosh (L - s) * g s)) -
          ((sinh L)⁻¹ * sinh (L - x) * cosh x + (sinh L)⁻¹ * sinh x * cosh (L - x)) * g x := by
          ring
      _ = _ := by rw [hsin, one_mul]
  rw [hval] at hcomb
  exact hcomb.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    rw [intervalNeumannResolventDeriv_def, htail y])

private lemma hasDerivAt_intervalNeumannResolvent_of_continuous {L x : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ} (hg : Continuous g) (hx : x ∈ Icc 0 L) :
    HasDerivAt (intervalNeumannResolvent L g) (intervalNeumannResolventDeriv L g x) x := by
  set I₀ : ℝ := ∫ s in (0 : ℝ)..L, cosh (L - s) * g s
  set J₀ : ℝ := ∫ s in (0 : ℝ)..L, cosh s * g s
  have hsplit_der := hasDerivAt_intervalNeumannSplit (L := L) hg x
  rcases lt_or_eq_of_le hx.1 with hx0 | hx0_eq
  · rcases lt_or_eq_of_le hx.2 with hxL | hxL_eq
    · refine hsplit_der.congr_of_eventuallyEq <|
        Filter.Eventually.mono (Icc_mem_nhds hx0 hxL) fun y hy ↦
          intervalNeumannResolvent_eq_split hg hy
    · rw [hxL_eq]
      have hleft : HasDerivWithinAt (intervalNeumannResolvent L g) 0 (Iic L) L := by
        have hsp := ((hasDerivAt_intervalNeumannSplit (L := L) hg L).congr_deriv
          (intervalNeumannResolventDeriv_right L g)).hasDerivWithinAt (s := Iic L)
        exact hsp.congr_of_eventuallyEq
          (Filter.Eventually.mono (Icc_mem_nhdsLE hL) fun y hy ↦
            intervalNeumannResolvent_eq_split hg hy)
          (intervalNeumannResolvent_eq_split hg (right_mem_Icc.mpr hL.le))
      have hright : HasDerivWithinAt (intervalNeumannResolvent L g) 0 (Ici L) L := by
        have hd : HasDerivAt (fun y ↦ (sinh L)⁻¹ * J₀ * cosh (L - y)) 0 L := by
          convert (hasDerivAt_cosh_sub L L).const_mul ((sinh L)⁻¹ * J₀) using 1; simp
        exact hd.hasDerivWithinAt.congr
          (fun y hy ↦ intervalNeumannResolvent_eq_right hL.le g (mem_Ici.mp hy))
          (intervalNeumannResolvent_eq_right hL.le g le_rfl)
      rw [intervalNeumannResolventDeriv_right, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
      exact hleft.union hright
  · rw [← hx0_eq]
    have hright : HasDerivWithinAt (intervalNeumannResolvent L g) 0 (Ici (0 : ℝ)) (0 : ℝ) := by
      have hsp := ((hasDerivAt_intervalNeumannSplit (L := L) hg 0).congr_deriv
        (intervalNeumannResolventDeriv_zero L g)).hasDerivWithinAt (s := Ici (0 : ℝ))
      exact hsp.congr_of_eventuallyEq
        (Filter.Eventually.mono (Icc_mem_nhdsGE hL) fun y hy ↦
          intervalNeumannResolvent_eq_split hg hy)
        (intervalNeumannResolvent_eq_split hg (left_mem_Icc.mpr hL.le))
    have hleft : HasDerivWithinAt (intervalNeumannResolvent L g) 0 (Iic (0 : ℝ)) (0 : ℝ) := by
      have hd : HasDerivAt (fun y ↦ (sinh L)⁻¹ * I₀ * cosh y) 0 0 := by
        convert (hasDerivAt_cosh 0).const_mul ((sinh L)⁻¹ * I₀) using 1; simp
      exact hd.hasDerivWithinAt.congr
        (fun y hy ↦ intervalNeumannResolvent_eq_left hL.le g (mem_Iic.mp hy))
        (intervalNeumannResolvent_eq_left hL.le g le_rfl)
    rw [intervalNeumannResolventDeriv_zero, ← hasDerivWithinAt_univ, ← Iic_union_Ici]
    exact hleft.union hright

/-- Global differentiability on `ℝ` of `intervalNeumannResolvent L g` when `0 < L` and
`ContinuousOn g (Icc 0 L)`. -/
theorem differentiable_intervalNeumannResolvent {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) : Differentiable ℝ (intervalNeumannResolvent L g) := by
  let gExt : ℝ → ℝ := fun s ↦ g (max 0 (min L s))
  have hgExt : Continuous gExt := continuous_IccExtend_of_continuousOn hL.le hg
  rw [intervalNeumannResolvent_eq_clamp hL.le g]
  intro x
  rcases lt_or_ge x 0 with hx0 | hx0
  · set I₀ : ℝ := ∫ s in (0 : ℝ)..L, cosh (L - s) * gExt s
    exact ((hasDerivAt_cosh x).const_mul ((sinh L)⁻¹ * I₀)).congr_of_eventuallyEq
      (Filter.Eventually.mono (Iio_mem_nhds hx0) fun y hy ↦
        intervalNeumannResolvent_eq_left hL.le gExt hy.le) |>.differentiableAt
  · rcases le_or_gt x L with hxL | hxL
    · exact (hasDerivAt_intervalNeumannResolvent_of_continuous hL hgExt ⟨hx0, hxL⟩).differentiableAt
    · set J₀ : ℝ := ∫ s in (0 : ℝ)..L, cosh s * gExt s
      have hd : HasDerivAt (fun y ↦ (sinh L)⁻¹ * J₀ * cosh (L - y))
          (-((sinh L)⁻¹ * J₀ * sinh (L - x))) x := by
        convert (hasDerivAt_cosh_sub L x).const_mul ((sinh L)⁻¹ * J₀) using 1; ring
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.mono (Ioi_mem_nhds hxL) fun y hy ↦
        intervalNeumannResolvent_eq_right hL.le gExt hy.le)).differentiableAt

/-- Continuity of `intervalNeumannResolvent L g` on `ℝ` when `0 < L` and
`ContinuousOn g (Icc 0 L)`. -/
theorem continuous_intervalNeumannResolvent {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) : Continuous (intervalNeumannResolvent L g) :=
  (differentiable_intervalNeumannResolvent hL hg).continuous

/-- Continuity of `intervalNeumannResolventDeriv L g` on `[0, L]` when `0 < L` and
`ContinuousOn g (Icc 0 L)`. -/
theorem continuousOn_intervalNeumannResolventDeriv {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) :
    ContinuousOn (intervalNeumannResolventDeriv L g) (Icc 0 L) := by
  let gExt : ℝ → ℝ := fun s ↦ g (max 0 (min L s))
  have hgExt : Continuous gExt := continuous_IccExtend_of_continuousOn hL.le hg
  have hd : Differentiable ℝ (intervalNeumannResolventDeriv L gExt) := fun x ↦
    (hasDerivAt_intervalNeumannResolventDeriv_of_continuous_all hL hgExt x).differentiableAt
  exact hd.continuous.continuousOn.congr (intervalNeumannResolventDeriv_eqOn_clamp L g)

/-- Classical first derivative of `intervalNeumannResolvent L g` on `[0, L]` when `0 < L` and
`ContinuousOn g (Icc 0 L)`. -/
theorem hasDerivAt_intervalNeumannResolvent {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (hx : x ∈ Icc 0 L) :
    HasDerivAt (intervalNeumannResolvent L g) (intervalNeumannResolventDeriv L g x) x := by
  have hgExt := continuous_IccExtend_of_continuousOn hL.le hg
  rw [intervalNeumannResolvent_eq_clamp hL.le g, intervalNeumannResolventDeriv_eqOn_clamp L g hx]
  exact hasDerivAt_intervalNeumannResolvent_of_continuous hL hgExt hx

/-- Pointwise evaluation of `deriv (intervalNeumannResolvent L g)` on `[0, L]`. -/
theorem deriv_intervalNeumannResolvent {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (hx : x ∈ Icc 0 L) :
    deriv (intervalNeumannResolvent L g) x = intervalNeumannResolventDeriv L g x :=
  (hasDerivAt_intervalNeumannResolvent hL hg hx).deriv

/-- Left-endpoint Neumann derivative vanishing `deriv (intervalNeumannResolvent L g) 0 = 0`. -/
theorem deriv_intervalNeumannResolvent_zero {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) :
    deriv (intervalNeumannResolvent L g) 0 = 0 := by
  rw [deriv_intervalNeumannResolvent hL hg (left_mem_Icc.mpr hL.le),
    intervalNeumannResolventDeriv_zero]

/-- Right-endpoint Neumann derivative vanishing `deriv (intervalNeumannResolvent L g) L = 0`. -/
theorem deriv_intervalNeumannResolvent_right {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) :
    deriv (intervalNeumannResolvent L g) L = 0 := by
  rw [deriv_intervalNeumannResolvent hL hg (right_mem_Icc.mpr hL.le),
    intervalNeumannResolventDeriv_right]

/-- Left-endpoint homogeneous Neumann boundary condition for `intervalNeumannResolvent L g`. -/
theorem hasDerivWithinAt_intervalNeumannResolvent_zero {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) :
    HasDerivWithinAt (intervalNeumannResolvent L g) 0 (Ici 0) 0 := by
  simpa using (hasDerivAt_intervalNeumannResolvent hL hg (left_mem_Icc.mpr hL.le)).hasDerivWithinAt

/-- Right-endpoint homogeneous Neumann boundary condition for `intervalNeumannResolvent L g`. -/
theorem hasDerivWithinAt_intervalNeumannResolvent_right {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) :
    HasDerivWithinAt (intervalNeumannResolvent L g) 0 (Iic L) L := by
  simpa using
    (hasDerivAt_intervalNeumannResolvent hL hg (right_mem_Icc.mpr hL.le)).hasDerivWithinAt

/-- Closed-interval second derivative of `intervalNeumannResolvent L g` on `[0, L]` (including both
endpoints): `HasDerivWithinAt (intervalNeumannResolventDeriv L g) (u x - g x) (Icc 0 L) x`. -/
theorem hasDerivWithinAt_intervalNeumannResolventDeriv_Icc {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (hx : x ∈ Icc 0 L) :
    HasDerivWithinAt (intervalNeumannResolventDeriv L g)
      (intervalNeumannResolvent L g x - g x) (Icc 0 L) x := by
  let gExt : ℝ → ℝ := fun s ↦ g (max 0 (min L s))
  have hgExt : Continuous gExt := continuous_IccExtend_of_continuousOn hL.le hg
  have hd :=
    (hasDerivAt_intervalNeumannResolventDeriv_of_continuous_all hL hgExt x).hasDerivWithinAt
      (s := Icc 0 L)
  have hres : intervalNeumannResolvent L g x = intervalNeumannSplit L gExt x := by
    rw [intervalNeumannResolvent_eq_clamp hL.le g, intervalNeumannResolvent_eq_split hgExt hx]
  have hgx : g x = gExt x := by
    dsimp only [gExt]; rw [min_eq_right hx.2, max_eq_right hx.1]
  rw [← hres, ← hgx] at hd
  exact hd.congr (fun y hy ↦ intervalNeumannResolventDeriv_eqOn_clamp L g hy)
    (intervalNeumannResolventDeriv_eqOn_clamp L g hx)

/-- Classical Helmholtz ODE identity `-v'' + v = g` on `(0, L)` when `0 < L` and
`ContinuousOn g (Icc 0 L)`. -/
theorem hasDerivAt_intervalNeumannResolventDeriv {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (hx : x ∈ Ioo 0 L) :
    HasDerivAt (intervalNeumannResolventDeriv L g) (intervalNeumannResolvent L g x - g x) x :=
  (hasDerivWithinAt_intervalNeumannResolventDeriv_Icc hL hg (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- Pointwise Helmholtz differential identity `u(x) - u''(x) = g(x)` on `(0, L)` when `0 < L` and
`ContinuousOn g (Icc 0 L)`. -/
theorem sub_deriv_deriv_intervalNeumannResolvent {L x : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (hx : x ∈ Ioo 0 L) :
    intervalNeumannResolvent L g x - deriv (deriv (intervalNeumannResolvent L g)) x = g x := by
  have hev : deriv (intervalNeumannResolvent L g) =ᶠ[𝓝 x] intervalNeumannResolventDeriv L g := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact deriv_intervalNeumannResolvent hL hg hy
  have hd2 := (hasDerivAt_intervalNeumannResolventDeriv hL hg hx).congr_of_eventuallyEq hev
  rw [hd2.deriv]
  ring

/-- Classical `C²([0, L])` regularity of `intervalNeumannResolvent L g` when `0 < L` and
`ContinuousOn g (Icc 0 L)`. -/
theorem contDiffOn_intervalNeumannResolvent {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) :
    ContDiffOn ℝ 2 (intervalNeumannResolvent L g) (Icc 0 L) := by
  let gExt : ℝ → ℝ := fun s ↦ g (max 0 (min L s))
  have hgExt : Continuous gExt := continuous_IccExtend_of_continuousOn hL.le hg
  have hd1 : ∀ x, HasDerivAt (intervalNeumannSplit L gExt)
      (intervalNeumannResolventDeriv L gExt x) x :=
    hasDerivAt_intervalNeumannSplit hgExt
  have hd2 : ∀ x, HasDerivAt (intervalNeumannResolventDeriv L gExt)
      (intervalNeumannSplit L gExt x - gExt x) x :=
    hasDerivAt_intervalNeumannResolventDeriv_of_continuous_all hL hgExt
  have hS_cont : Continuous (intervalNeumannSplit L gExt) :=
    Differentiable.continuous fun x ↦ (hd1 x).differentiableAt
  have hc1 : ContDiff ℝ (1 : ℕ) (intervalNeumannResolventDeriv L gExt) := by
    rw [show ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd2 x).differentiableAt, by simp, ?_⟩
    rw [show deriv (intervalNeumannResolventDeriv L gExt) =
      fun x ↦ intervalNeumannSplit L gExt x - gExt x from funext fun x ↦ (hd2 x).deriv]
    exact contDiff_zero.mpr (hS_cont.sub hgExt)
  have hc2 : ContDiff ℝ 2 (intervalNeumannSplit L gExt) := by
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by rfl, contDiff_succ_iff_deriv]
    refine ⟨fun x ↦ (hd1 x).differentiableAt, by simp, ?_⟩
    rwa [show deriv (intervalNeumannSplit L gExt) = intervalNeumannResolventDeriv L gExt from
      funext fun x ↦ (hd1 x).deriv]
  refine hc2.contDiffOn.congr fun x hx ↦ ?_
  rw [intervalNeumannResolvent_eq_clamp hL.le g, intervalNeumannResolvent_eq_split hgExt hx]

/-- Uniform derivative bound on `[0, L]`:
`|intervalNeumannResolventDeriv L g x| ≤ M` whenever `0 < L`, `ContinuousOn g (Icc 0 L)`,
`x ∈ [0, L]`, and `|g s| ≤ M` on `[0, L]`. -/
theorem abs_intervalNeumannResolventDeriv_le {L M x : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (hx : x ∈ Icc 0 L) (hg_bdd : ∀ s ∈ Icc 0 L, |g s| ≤ M) :
    |intervalNeumannResolventDeriv L g x| ≤ M := by
  have hsinh_pos : 0 < sinh L := sinh_pos_iff.mpr hL
  have h1_int : IntervalIntegrable (fun s ↦ cosh s * g s) volume 0 x :=
    (((continuous_cosh.continuousOn.mul hg).mono (Icc_subset_Icc_right hx.2)).mono
      (by rw [uIcc_of_le hx.1])).intervalIntegrable
  have h2_int : IntervalIntegrable (fun s ↦ cosh (L - s) * g s) volume x L :=
    (((continuous_cosh.comp (continuous_const.sub continuous_id)).continuousOn.mul
      hg).mono (Icc_subset_Icc_left hx.1) |>.mono (by rw [uIcc_of_le hx.2])).intervalIntegrable
  have hb1 : |∫ s in (0 : ℝ)..x, cosh s * g s| ≤ M * sinh x := by
    calc |∫ s in (0 : ℝ)..x, cosh s * g s|
        ≤ ∫ s in (0 : ℝ)..x, |cosh s * g s| := intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ ∫ s in (0 : ℝ)..x, M * cosh s :=
          intervalIntegral.integral_mono_on hx.1 h1_int.abs
            ((continuous_cosh.const_mul M).intervalIntegrable 0 x) fun s hs ↦ by
              rw [abs_mul, abs_of_pos (cosh_pos s)]
              nlinarith [cosh_pos s, hg_bdd s ⟨hs.1, hs.2.trans hx.2⟩]
      _ = M * sinh x := by
          rw [intervalIntegral.integral_const_mul,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_sinh s)
              (continuous_cosh.intervalIntegrable 0 x), sinh_zero, sub_zero]
  have hb2 : |∫ s in x..L, cosh (L - s) * g s| ≤ M * sinh (L - x) := by
    calc |∫ s in x..L, cosh (L - s) * g s|
        ≤ ∫ s in x..L, |cosh (L - s) * g s| := intervalIntegral.abs_integral_le_integral_abs hx.2
      _ ≤ ∫ s in x..L, M * cosh (L - s) :=
          intervalIntegral.integral_mono_on hx.2 h2_int.abs
            (((continuous_cosh.comp (continuous_const.sub continuous_id)).const_mul
              M).intervalIntegrable x L) fun s hs ↦ by
              rw [abs_mul, abs_of_pos (cosh_pos (L - s))]
              nlinarith [cosh_pos (L - s), hg_bdd s ⟨hx.1.trans hs.1, hs.2⟩]
      _ = M * sinh (L - x) := by
          rw [intervalIntegral.integral_const_mul (μ := volume) M (fun s ↦ cosh (L - s)),
            intervalIntegral.integral_eq_sub_of_hasDerivAt
              (fun s _ ↦ (hasDerivAt_sinh_sub L s).neg.congr_deriv (neg_neg _))
              ((continuous_cosh.comp (continuous_const.sub continuous_id)).intervalIntegrable x L)]
          simp
  have hs_x_nn : 0 ≤ sinh x := sinh_nonneg_iff.mpr hx.1
  have hs_Lx_nn : 0 ≤ sinh (L - x) := sinh_nonneg_iff.mpr (sub_nonneg.mpr hx.2)
  have hM_nn : 0 ≤ M := le_trans (abs_nonneg _) (hg_bdd 0 (left_mem_Icc.mpr hL.le))
  have hratio : 2 * sinh x * sinh (L - x) ≤ sinh L := by
    rw [two_mul_sinh_mul_sinh_sub]
    have hdiff : cosh L - sinh L = exp (-L) := by rw [cosh_eq, sinh_eq]; ring
    linarith [one_le_cosh (2 * x - L), exp_le_one_iff.mpr (by linarith : -L ≤ 0)]
  rw [intervalNeumannResolventDeriv_def]
  calc |-(sinh L)⁻¹ * sinh (L - x) * (∫ s in (0 : ℝ)..x, cosh s * g s) +
        (sinh L)⁻¹ * sinh x * (∫ s in x..L, cosh (L - s) * g s)|
      ≤ (sinh L)⁻¹ * sinh (L - x) * |∫ s in (0 : ℝ)..x, cosh s * g s| +
        (sinh L)⁻¹ * sinh x * |∫ s in x..L, cosh (L - s) * g s| := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hsinh_pos),
            abs_of_nonneg hs_Lx_nn]
        · rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hsinh_pos), abs_of_nonneg hs_x_nn]
    _ ≤ (sinh L)⁻¹ * sinh (L - x) * (M * sinh x) +
        (sinh L)⁻¹ * sinh x * (M * sinh (L - x)) := by gcongr
    _ = ((2 * sinh x * sinh (L - x)) / sinh L) * M := by ring
    _ ≤ 1 * M := by gcongr; exact (div_le_one hsinh_pos).mpr hratio
    _ = M := one_mul _

/-- Classical uniqueness for the 1D Neumann Helmholtz equation `-w'' + w = g` on `[0, L]` (`0 < L`)
with homogeneous Neumann boundary conditions `w'(0⁺) = 0` and `w'(L⁻) = 0`. -/
theorem eq_intervalNeumannResolvent_of_ode {L : ℝ} (hL : 0 < L) {g w : ℝ → ℝ}
    (hg : ContinuousOn g (Icc 0 L)) (hw_cont : ContinuousOn w (Icc 0 L))
    (hw_diff : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ w x)
    (hw_diff2 : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ (deriv w) x)
    (hw_ode : ∀ x ∈ Ioo 0 L, -deriv (deriv w) x + w x = g x)
    (hw_zero : HasDerivWithinAt w 0 (Ici 0) 0)
    (hw_L : HasDerivWithinAt w 0 (Iic L) L) :
    ∀ x ∈ Icc 0 L, w x = intervalNeumannResolvent L g x := by
  let v := intervalNeumannResolvent L g
  let v' := intervalNeumannResolventDeriv L g
  let z : ℝ → ℝ := fun x ↦ w x - v x
  have hz_cont : ContinuousOn z (Icc 0 L) :=
    hw_cont.sub (continuous_intervalNeumannResolvent hL hg).continuousOn
  have hz_diff : ∀ x ∈ Ioo 0 L, DifferentiableAt ℝ z x := fun x hx ↦
    (hw_diff x hx).sub
      (hasDerivAt_intervalNeumannResolvent hL hg (Ioo_subset_Icc_self hx)).differentiableAt
  have hz_d2 : ∀ x ∈ Ioo 0 L,
      HasDerivAt (deriv z) (deriv (deriv w) x - (v x - g x)) x := fun x hx ↦ by
    have hEv : ∀ᶠ y in 𝓝 x, deriv z y = deriv w y - v' y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact ((hw_diff y hy).hasDerivAt.fun_sub
        (hasDerivAt_intervalNeumannResolvent hL hg (Ioo_subset_Icc_self hy))).deriv
    exact ((hw_diff2 x hx).hasDerivAt.sub
      (hasDerivAt_intervalNeumannResolventDeriv hL hg hx)).congr_of_eventuallyEq hEv
  have hz_ode : ∀ x ∈ Ioo 0 L, deriv (deriv z) x = z x := fun x hx ↦ by
    rw [(hz_d2 x hx).deriv]; have heq := hw_ode x hx; dsimp only [z, v]; linarith
  have hz_zero : HasDerivWithinAt z 0 (Ici 0) 0 := by
    simpa only [sub_zero] using
      hw_zero.fun_sub (hasDerivWithinAt_intervalNeumannResolvent_zero hL hg)
  have hz_L : HasDerivWithinAt z 0 (Iic L) L := by
    simpa only [sub_zero] using
      hw_L.fun_sub (hasDerivWithinAt_intervalNeumannResolvent_right hL hg)
  have hnp := nonpos_of_helmholtz_homogeneous hL hz_cont hz_diff
    (fun x hx ↦ (hz_d2 x hx).differentiableAt) hz_ode hz_zero hz_L
  have hnz_d2 : ∀ x ∈ Ioo 0 L, HasDerivAt (deriv fun y ↦ -z y) (-z x) x := fun x hx ↦ by
    have hEv : ∀ᶠ y in 𝓝 x, deriv (fun t ↦ -z t) y = -deriv z y := by
      filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
      exact (hz_diff y hy).hasDerivAt.neg.deriv
    have hneg_d : HasDerivAt (fun y ↦ -deriv z y) (-z x) x :=
      ((hz_d2 x hx).neg).congr_deriv (by have heq := hw_ode x hx; dsimp only [z, v]; linarith)
    exact hneg_d.congr_of_eventuallyEq hEv
  have hnn := nonpos_of_helmholtz_homogeneous hL hz_cont.neg
    (fun x hx ↦ (hz_diff x hx).neg) (fun x hx ↦ (hnz_d2 x hx).differentiableAt)
    (fun x hx ↦ (hnz_d2 x hx).deriv) (by simpa using hz_zero.neg) (by simpa using hz_L.neg)
  intro x hx
  exact sub_eq_zero.mp (le_antisymm (hnp x hx) (neg_nonpos.mp (hnn x hx)))

end IntegralResolvent

/-! ### Section 3: Explicit Evaluations and Boundary-Necessity Witness -/

section Witnesses

/-- Exact action of `intervalNeumannResolvent L` on constant functions on `[0, L]`:
`intervalNeumannResolvent L (fun _ ↦ c) x = c` for `0 < L` and `x ∈ [0, L]`. -/
theorem intervalNeumannResolvent_const {L x : ℝ} (hL : 0 < L) (c : ℝ) (hx : x ∈ Icc 0 L) :
    intervalNeumannResolvent L (fun _ ↦ c) x = c := by
  rw [intervalNeumannResolvent_def]
  have hcongr : (fun s ↦ intervalNeumannKernel L x s * c) =
      fun s ↦ c * intervalNeumannKernel L x s := funext fun s ↦ mul_comm _ _
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral_intervalNeumannKernel hL hx, mul_one]

/-- Exact eigenfunction evaluation of `intervalNeumannResolvent L` on the `j`-th cosine mode
`s ↦ cos (j π s / L)` for `0 < L` and `x ∈ [0, L]`. -/
theorem intervalNeumannResolvent_cos_mode {L x : ℝ} (hL : 0 < L) (j : ℕ) (hx : x ∈ Icc 0 L) :
    intervalNeumannResolvent L (fun s ↦ cos (j * π * s / L)) x =
      (1 + ((j : ℝ) * π / L) ^ 2)⁻¹ * cos (j * π * x / L) := by
  let k : ℝ := (j : ℝ) * π / L
  let c : ℝ := (1 + k ^ 2)⁻¹
  let w : ℝ → ℝ := fun y ↦ c * cos (k * y)
  let g : ℝ → ℝ := fun s ↦ cos (j * π * s / L)
  have hw_d1 : ∀ y : ℝ, HasDerivAt w (-c * k * sin (k * y)) y := fun y ↦ by
    have hlin : HasDerivAt (fun z : ℝ ↦ k * z) k y := by simpa using (hasDerivAt_id y).const_mul k
    exact (((hasDerivAt_cos (k * y)).comp y hlin).const_mul c).congr_deriv (by ring)
  have hw_d2 : ∀ y : ℝ, HasDerivAt (deriv w) (-c * k ^ 2 * cos (k * y)) y := fun y ↦ by
    rw [show deriv w = fun z ↦ -c * k * sin (k * z) from funext fun z ↦ (hw_d1 z).deriv]
    have hlin : HasDerivAt (fun z : ℝ ↦ k * z) k y := by simpa using (hasDerivAt_id y).const_mul k
    exact (((hasDerivAt_sin (k * y)).comp y hlin).const_mul (-c * k)).congr_deriv (by ring)
  have hw_ode : ∀ y ∈ Ioo 0 L, -deriv (deriv w) y + w y = g y := fun y _ ↦ by
    rw [(hw_d2 y).deriv]
    have hc_mul : c * (1 + k ^ 2) = 1 := inv_mul_cancel₀ (by positivity)
    calc -(-c * k ^ 2 * cos (k * y)) + c * cos (k * y)
        = (c * (1 + k ^ 2)) * cos (k * y) := by ring
      _ = cos (j * π * y / L) := by rw [hc_mul, one_mul]; congr 1; dsimp only [k]; ring
  have hw_L : HasDerivWithinAt w 0 (Iic L) L := by
    have hkL : k * L = (j : ℝ) * π := by dsimp only [k]; field_simp [hL.ne']
    have hsinL : sin (k * L) = 0 := by rw [hkL]; exact Real.sin_nat_mul_pi j
    simpa [hsinL] using (hw_d1 L).hasDerivWithinAt
  have heq := eq_intervalNeumannResolvent_of_ode hL (g := g)
    (by fun_prop : Continuous g).continuousOn
    (by fun_prop : Continuous w).continuousOn (fun y _ ↦ (hw_d1 y).differentiableAt)
    (fun y _ ↦ (hw_d2 y).differentiableAt) hw_ode
    (by simpa using (hw_d1 0).hasDerivWithinAt) hw_L x hx
  change intervalNeumannResolvent L g x = _
  rw [← heq]; dsimp only [w, c, k]; congr 2; ring

/-- Boundary-condition necessity witness: on `[0, 1]`, `w(x) = x` solves `-w'' + w = x` on
`(0, 1)` but fails the homogeneous Neumann boundary conditions (`w'(0⁺) = 1 ≠ 0`,
`w'(1⁻) = 1 ≠ 0`), and strictly differs from `intervalNeumannResolvent 1 id` at `x = 0`. -/
theorem intervalNeumannResolvent_boundary_counterexample :
    let w : ℝ → ℝ := fun x ↦ x
    (∀ x ∈ Ioo (0 : ℝ) 1, -deriv (deriv w) x + w x = w x) ∧
      HasDerivWithinAt w 1 (Ici 0) 0 ∧ HasDerivWithinAt w 1 (Iic 1) 1 ∧
      w 0 < intervalNeumannResolvent 1 w 0 := by
  have hd1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ y) 1 x := fun x ↦ hasDerivAt_id x
  have hder : deriv (fun y : ℝ ↦ y) = fun _ ↦ (1 : ℝ) := funext fun y ↦ (hd1 y).deriv
  have hd2 : ∀ x : ℝ, deriv (deriv (fun y : ℝ ↦ y)) x = 0 := fun x ↦ by rw [hder, deriv_const]
  refine ⟨fun x _ ↦ by rw [hd2 x]; ring, (hd1 0).hasDerivWithinAt, (hd1 1).hasDerivWithinAt, ?_⟩
  exact intervalNeumannResolvent_pos zero_lt_one continuousOn_id
    (fun _ hs ↦ hs.1) ⟨1, right_mem_Icc.mpr zero_le_one, zero_lt_one⟩ 0

end Witnesses

end PDE

end
