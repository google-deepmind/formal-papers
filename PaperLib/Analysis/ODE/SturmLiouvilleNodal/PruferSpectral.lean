/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SturmLiouvilleNodal.Prufer

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sturm–Prüfer Comparison, Strict Spectral Monotonicity, and `λ → ±∞` Asymptotics

Global spectral parameter dependence of `λ ↦ ODE.slPruferPhase q λ a b` for `-y'' + q(x) y = λ y`
with integrable real potential `q ∈ L¹([a, b])`:

1. **Rescaled Prüfer angle diffeomorphism and constant-potential Dirichlet eigenvalues**:
   exact terminal phase `ODE.slPruferPhase_const_eigenvalue_terminal` and interior nodal count
   `ODE.ncard_setOf_mem_Ioo_slFundamentalS_const_eigenvalue` at `λ = c + (k * π / (b - a))^2`
   (`1 ≤ k`, `a < b`).
2. **Sturm–Prüfer comparison and strict spectral monotonicity**:
   comparison `ODE.slPruferPhase_le_slPruferPhase` under `q₂ ≤ᵐ q₁` and `λ₁ ≤ λ₂`, strict spectral
   monotonicity `ODE.slPruferPhase_lt_slPruferPhase_of_lt`,
   `ODE.strictMono_slPruferPhase_of_mem_Ioc`, and `ODE.strictMono_slPruferPhase_terminal`, plus
   `ODE.not_strictMono_slPruferPhase_initial`.
3. **High-energy (`λ → +∞`) and low-energy (`λ → -∞`) spectral asymptotics**:
   quantitative high-energy lower bound `ODE.sqrt_mul_sub_le_slPruferPhase`, divergence
   `ODE.tendsto_slPruferPhase_atTop` (`θ(b; λ) → +∞` as `λ → +∞`), and decay
   `ODE.tendsto_slPruferPhase_atBot` (`θ(b; λ) → 0` as `λ → -∞`).

## Main declarations

* `ODE.slPruferPhase_const_eigenvalue_terminal`,
  `ODE.ncard_setOf_mem_Ioo_slFundamentalS_const_eigenvalue`.
* `ODE.slPruferPhase_le_slPruferPhase`, `ODE.slPruferPhase_lt_slPruferPhase_of_lt`,
  `ODE.strictMono_slPruferPhase_of_mem_Ioc`, `ODE.strictMono_slPruferPhase_terminal`,
  `ODE.not_strictMono_slPruferPhase_initial`.
* `ODE.sqrt_mul_sub_le_slPruferPhase`, `ODE.tendsto_slPruferPhase_atTop`,
  `ODE.tendsto_slPruferPhase_atBot`.

## References

* Yuchao He, Mengda Wu, Yonghui Xia, Meirong Zhang, *A novel and application-oriented inverse
  nodal problem for Sturm-Liouville operators*, arXiv:2505.19129 (2025) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Rescaled Angle Diffeomorphism and Constant-Potential Dirichlet Eigenvalues -/

section RescaledAngle

private noncomputable def slAngleDenom (α s : ℝ) : ℝ := Real.cos s ^ 2 + α ^ 2 * Real.sin s ^ 2

private lemma slAngleDenom_pos {α : ℝ} (hα : 0 < α) (s : ℝ) : 0 < slAngleDenom α s := by
  dsimp only [slAngleDenom]
  by_cases hsin : Real.sin s = 0
  · have hcos : Real.cos s ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq s, show Real.sin s ^ 2 = 0 by simp [hsin]]
    rw [hcos, hsin]; positivity
  · have hpos : 0 < α ^ 2 * Real.sin s ^ 2 := mul_pos (pow_pos hα 2) (sq_pos_of_ne_zero hsin)
    linarith [sq_nonneg (Real.cos s)]

private noncomputable def slRescaledAngle (α u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, α / slAngleDenom α s

private lemma hasDerivAt_slRescaledAngle {α : ℝ} (hα : 0 < α) (u : ℝ) :
    HasDerivAt (slRescaledAngle α) (α / slAngleDenom α u) u := by
  have hcont : Continuous (fun s ↦ α / slAngleDenom α s) :=
    continuous_const.div
      ((Real.continuous_cos.pow 2).add (continuous_const.mul (Real.continuous_sin.pow 2)))
      fun s ↦ (slAngleDenom_pos hα s).ne'
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 u)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 u)) hcont.continuousAt

private lemma contDiff_one_slRescaledAngle {α : ℝ} (hα : 0 < α) :
    ContDiff ℝ 1 (slRescaledAngle α) := by
  have hcont : Continuous (fun s ↦ α / slAngleDenom α s) :=
    continuous_const.div
      ((Real.continuous_cos.pow 2).add (continuous_const.mul (Real.continuous_sin.pow 2)))
      fun s ↦ (slAngleDenom_pos hα s).ne'
  exact contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_slRescaledAngle hα u).differentiableAt,
    hcont.congr fun u ↦ (hasDerivAt_slRescaledAngle hα u).deriv.symm⟩

private lemma strictMono_slRescaledAngle {α : ℝ} (hα : 0 < α) :
    StrictMono (slRescaledAngle α) :=
  strictMono_of_deriv_pos fun u ↦ by
    rw [(hasDerivAt_slRescaledAngle hα u).deriv]
    exact div_pos hα (slAngleDenom_pos hα u)

private lemma cos_and_sin_slRescaledAngle {α : ℝ} (hα : 0 < α) (u : ℝ) :
    Real.cos (slRescaledAngle α u) = Real.cos u / Real.sqrt (slAngleDenom α u) ∧
      Real.sin (slRescaledAngle α u) = α * Real.sin u / Real.sqrt (slAngleDenom α u) := by
  let R : ℝ → ℝ := fun s ↦ Real.sqrt (slAngleDenom α s)
  let X : ℝ → ℝ := fun s ↦ Real.cos s / R s
  let Y : ℝ → ℝ := fun s ↦ α * Real.sin s / R s
  let g : ℝ → ℝ := slRescaledAngle α
  let Φ : ℝ → ℝ := fun s ↦ Real.cos (g s) * X s + Real.sin (g s) * Y s
  have hR_pos : ∀ s, 0 < R s := fun s ↦ Real.sqrt_pos.mpr (slAngleDenom_pos hα s)
  have hR_sq : ∀ s, R s ^ 2 = slAngleDenom α s := fun s ↦ Real.sq_sqrt (slAngleDenom_pos hα s).le
  have hdΦ : ∀ s, HasDerivAt Φ 0 s := fun s ↦ by
    have hD_pos := slAngleDenom_pos hα s
    have hdD : HasDerivAt (slAngleDenom α) ((2 * α ^ 2 - 2) * Real.sin s * Real.cos s) s :=
      (((Real.hasDerivAt_cos s).pow 2).add
        (((Real.hasDerivAt_sin s).pow 2).const_mul (α ^ 2))).congr_deriv (by ring)
    have hdR : HasDerivAt R (((α ^ 2 - 1) * Real.sin s * Real.cos s) / R s) s :=
      (hdD.sqrt hD_pos.ne').congr_deriv (by dsimp only [R]; field_simp [(hR_pos s).ne'])
    have hdX : HasDerivAt X (-(α / slAngleDenom α s) * Y s) s := by
      refine ((Real.hasDerivAt_cos s).div hdR (hR_pos s).ne').congr_deriv ?_
      dsimp only [Y]; rw [← hR_sq s]
      have hsq : R s ^ 2 = Real.cos s ^ 2 + α ^ 2 * Real.sin s ^ 2 := hR_sq s
      have hc2 : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
      have hR_ne := (hR_pos s).ne'
      field_simp [hR_ne]
      rw [hsq, hc2]; ring
    have hdY : HasDerivAt Y ((α / slAngleDenom α s) * X s) s := by
      refine (((Real.hasDerivAt_sin s).const_mul α).div hdR (hR_pos s).ne').congr_deriv ?_
      dsimp only [X]; rw [← hR_sq s]
      have hsq : R s ^ 2 = Real.cos s ^ 2 + α ^ 2 * Real.sin s ^ 2 := hR_sq s
      have hc2 : Real.cos s ^ 2 = 1 - Real.sin s ^ 2 := by linarith [Real.sin_sq_add_cos_sq s]
      have hR_ne := (hR_pos s).ne'
      field_simp [hR_ne]
      rw [hsq, hc2]; ring
    have hdg := hasDerivAt_slRescaledAngle hα s
    exact ((hdg.cos.mul hdX).add (hdg.sin.mul hdY)).congr_deriv (by ring)
  have hΦ_const : Φ u = Φ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hdΦ s).differentiableAt) (fun s ↦ (hdΦ s).deriv) u 0
  have hΦ0 : Φ 0 = 1 := by simp [Φ, g, slRescaledAngle, X, Y, R, slAngleDenom]
  have hXY_sq : X u ^ 2 + Y u ^ 2 = 1 := by
    dsimp only [X, Y]
    rw [div_pow, div_pow, mul_pow, ← add_div, hR_sq u]
    exact div_self (slAngleDenom_pos hα u).ne'
  have hsum_sq : (Real.cos (g u) - X u) ^ 2 + (Real.sin (g u) - Y u) ^ 2 = 0 := by
    have hcs := Real.sin_sq_add_cos_sq (g u)
    have hΦu : Φ u = 1 := hΦ_const.trans hΦ0
    dsimp only [Φ] at hΦu
    linarith [hcs, hXY_sq, hΦu]
  have hx0 : Real.cos (g u) - X u = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Real.sin (g u) - Y u)]) (sq_nonneg _))
  have hy0 : Real.sin (g u) - Y u = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (by linarith [sq_nonneg (Real.cos (g u) - X u)]) (sq_nonneg _))
  exact ⟨sub_eq_zero.mp hx0, sub_eq_zero.mp hy0⟩

private lemma slRescaledAngle_zero (α : ℝ) : slRescaledAngle α 0 = 0 := by simp [slRescaledAngle]

private lemma slRescaledAngle_pi_div_two {α : ℝ} (hα : 0 < α) :
    slRescaledAngle α (Real.pi / 2) = Real.pi / 2 := by
  have h0 : 0 ≤ slRescaledAngle α (Real.pi / 2) := by
    rw [← slRescaledAngle_zero α]
    exact (strictMono_slRescaledAngle hα).monotone (by positivity)
  have hle : slRescaledAngle α (Real.pi / 2) ≤ Real.pi / 2 := by
    by_contra! hgt
    obtain ⟨u₀, hu₀, hgu₀⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ Real.pi / 2)
      (contDiff_one_slRescaledAngle hα).continuous.continuousOn
      ⟨by simpa [slRescaledAngle_zero] using (by positivity : (0 : ℝ) < Real.pi / 2), hgt⟩
    have hcos_pos : 0 < Real.cos u₀ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hu₀.1], hu₀.2⟩
    have hcos_eq := (cos_and_sin_slRescaledAngle hα u₀).1
    rw [hgu₀, Real.cos_pi_div_two] at hcos_eq
    exact (div_pos hcos_pos (Real.sqrt_pos.mpr (slAngleDenom_pos hα u₀))).ne' hcos_eq.symm
  have hcos_pi2 : Real.cos (slRescaledAngle α (Real.pi / 2)) = 0 := by
    rw [(cos_and_sin_slRescaledAngle hα (Real.pi / 2)).1, Real.cos_pi_div_two, zero_div]
  have harccos := Real.arccos_cos h0 (hle.trans (by linarith [Real.pi_pos]))
  rw [hcos_pi2, Real.arccos_zero] at harccos
  exact harccos.symm

private lemma slRescaledAngle_pi {α : ℝ} (hα : 0 < α) : slRescaledAngle α Real.pi = Real.pi := by
  let f : ℝ → ℝ := fun s ↦ α / slAngleDenom α s
  have hf_cont : Continuous f :=
    continuous_const.div
      ((Real.continuous_cos.pow 2).add (continuous_const.mul (Real.continuous_sin.pow 2)))
      fun s ↦ (slAngleDenom_pos hα s).ne'
  have hsymm : ∀ s, f (Real.pi - s) = f s := fun s ↦ by
    simp only [f, slAngleDenom, Real.cos_pi_sub, Real.sin_pi_sub, neg_sq]
  have h2 : (∫ s in (Real.pi / 2)..Real.pi, f s) = ∫ s in (0 : ℝ)..(Real.pi / 2), f s := by
    have hc := intervalIntegral.integral_comp_sub_left f Real.pi (a := Real.pi / 2) (b := Real.pi)
    rw [sub_self, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
    rw [← hc]
    exact intervalIntegral.integral_congr fun s _ ↦ (hsymm s).symm
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 (Real.pi / 2))
    (hf_cont.intervalIntegrable (μ := volume) (Real.pi / 2) Real.pi)
  change slRescaledAngle α (Real.pi / 2) + ∫ s in (Real.pi / 2)..Real.pi, f s =
    slRescaledAngle α Real.pi at hadj
  rw [h2, show (∫ s in (0 : ℝ)..(Real.pi / 2), f s) = slRescaledAngle α (Real.pi / 2) from rfl,
    slRescaledAngle_pi_div_two hα] at hadj
  linarith

private lemma slRescaledAngle_add_pi {α : ℝ} (hα : 0 < α) (u : ℝ) :
    slRescaledAngle α (u + Real.pi) = slRescaledAngle α u + Real.pi := by
  let f : ℝ → ℝ := fun s ↦ α / slAngleDenom α s
  have hf_cont : Continuous f :=
    continuous_const.div
      ((Real.continuous_cos.pow 2).add (continuous_const.mul (Real.continuous_sin.pow 2)))
      fun s ↦ (slAngleDenom_pos hα s).ne'
  have hper : ∀ s, f (s + Real.pi) = f s := fun s ↦ by
    simp only [f, slAngleDenom, Real.cos_add_pi, Real.sin_add_pi, neg_sq]
  have hshift : (∫ s in Real.pi..(u + Real.pi), f s) = slRescaledAngle α u := by
    have hc : (∫ s in (0 : ℝ)..u, f (s + Real.pi)) = ∫ s in Real.pi..(u + Real.pi), f s := by
      simpa only [zero_add] using
        intervalIntegral.integral_comp_add_right f Real.pi (a := (0 : ℝ)) (b := u)
    rw [← hc]
    exact intervalIntegral.integral_congr fun s _ ↦ hper s
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hf_cont.intervalIntegrable (μ := volume) 0 Real.pi)
    (hf_cont.intervalIntegrable (μ := volume) Real.pi (u + Real.pi))
  change slRescaledAngle α Real.pi + ∫ s in Real.pi..(u + Real.pi), f s =
    slRescaledAngle α (u + Real.pi) at hadj
  rw [slRescaledAngle_pi hα, hshift] at hadj
  linarith

private lemma slRescaledAngle_int_mul_pi {α : ℝ} (hα : 0 < α) (k : ℤ) :
    slRescaledAngle α ((k : ℝ) * Real.pi) = (k : ℝ) * Real.pi := by
  induction k using Int.induction_on with
  | zero => simp [slRescaledAngle_zero]
  | succ n ih => push_cast at ih ⊢; rw [add_one_mul, slRescaledAngle_add_pi hα, ih]
  | pred n ih =>
    have h := slRescaledAngle_add_pi hα (((-n - 1 : ℤ) : ℝ) * Real.pi)
    have harg : ((-n - 1 : ℤ) : ℝ) * Real.pi + Real.pi = ((-n : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [harg, ih] at h; push_cast at h ⊢; linarith

private lemma abs_slRescaledAngle_sub_le_pi {α : ℝ} (hα : 0 < α) (u : ℝ) :
    |slRescaledAngle α u - u| ≤ Real.pi := by
  let m : ℤ := ⌊u / Real.pi⌋
  have hm_le : (m : ℝ) * Real.pi ≤ u :=
    (le_div_iff₀ Real.pi_pos).mp (Int.floor_le (u / Real.pi))
  have hu_le : u ≤ ((m + 1 : ℤ) : ℝ) * Real.pi := by
    have hlt := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one (u / Real.pi))
    push_cast; exact hlt.le
  have hmono := (strictMono_slRescaledAngle hα).monotone
  have hg_lo : (m : ℝ) * Real.pi ≤ slRescaledAngle α u := by
    simpa only [slRescaledAngle_int_mul_pi hα m] using hmono hm_le
  have hg_hi : slRescaledAngle α u ≤ ((m + 1 : ℤ) : ℝ) * Real.pi := by
    simpa only [slRescaledAngle_int_mul_pi hα (m + 1)] using hmono hu_le
  push_cast at hu_le hg_hi
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private lemma slPruferPhase_zero_sq_eq_rescaledAngle {ω a b x : ℝ}
    (hab : a ≤ b) (hω : 0 < ω) (hx : x ∈ Icc a b) :
    slPruferPhase 0 (ω ^ 2) a b x = slRescaledAngle (1 / ω) (ω * (x - a)) := by
  have hα : 0 < 1 / ω := one_div_pos.mpr hω
  let ψ : ℝ → ℝ := fun t ↦ slRescaledAngle (1 / ω) (ω * (t - a))
  have hdψ : ∀ t : ℝ, HasDerivAt ψ
      (Real.cos (ψ t) ^ 2 + (ω ^ 2 - (0 : ℝ → ℝ) t) * Real.sin (ψ t) ^ 2) t := fun t ↦ by
    have hlin : HasDerivAt (fun s ↦ ω * (s - a)) ω t := by
      simpa only [sub_zero, mul_one] using ((hasDerivAt_id' t).sub_const a).const_mul ω
    refine ((hasDerivAt_slRescaledAngle hα (ω * (t - a))).comp t hlin).congr_deriv ?_
    obtain ⟨hcos, hsin⟩ := cos_and_sin_slRescaledAngle hα (ω * (t - a))
    simp only [Pi.zero_apply, sub_zero, ψ] at hcos hsin ⊢
    rw [hcos, hsin, div_pow, div_pow, Real.sq_sqrt (slAngleDenom_pos hα _).le]
    have hD_ne := (slAngleDenom_pos hα (ω * (t - a))).ne'
    have hω_ne := hω.ne'
    have hc2 : Real.cos (ω * (t - a)) ^ 2 = 1 - Real.sin (ω * (t - a)) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (ω * (t - a))]
    field_simp [hD_ne, hω_ne]
    rw [hc2]; ring
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun t ↦ (hdψ t).continuousAt
  have hf_cont : Continuous (fun t ↦
      Real.cos (ψ t) ^ 2 + (ω ^ 2 - (0 : ℝ → ℝ) t) * Real.sin (ψ t) ^ 2) :=
    ((Real.continuous_cos.comp hψ_cont).pow 2).add
      ((continuous_const.sub continuous_const).mul ((Real.continuous_sin.comp hψ_cont).pow 2))
  refine (eqOn_slPruferPhase_of_eq_intervalIntegral (ψ := ψ) hab integrableOn_zero
    hψ_cont.continuousOn (fun t _ ↦ ?_) hx).symm
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hdψ s)
    (hf_cont.intervalIntegrable a t)
  have hψa : ψ a = 0 := by simp [ψ, slRescaledAngle_zero]
  simp only [Pi.zero_apply] at hftc ⊢
  linarith

/-- **Terminal Prüfer phase at the `k`-th Dirichlet eigenvalue `c + (k * π / (b - a))^2` of a
constant potential `q = c`**: for `a < b` and `1 ≤ k`,
`slPruferPhase (fun _ ↦ c) (c + (k * π / (b - a))^2) a b b = k * π`. -/
theorem slPruferPhase_const_eigenvalue_terminal {c a b : ℝ} {k : ℕ}
    (hab : a < b) (hk : 1 ≤ k) :
    slPruferPhase (fun _ ↦ c) (c + ((k : ℝ) * Real.pi / (b - a)) ^ 2) a b b =
      (k : ℝ) * Real.pi := by
  let ω : ℝ := (k : ℝ) * Real.pi / (b - a)
  have hba : 0 < b - a := sub_pos.mpr hab
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hω : 0 < ω := div_pos (mul_pos hk_pos Real.pi_pos) hba
  have hshift : slPruferPhase (fun _ ↦ c) (c + ω ^ 2) a b = slPruferPhase 0 (ω ^ 2) a b := by
    simpa [add_comm c (ω ^ 2)] using slPruferPhase_add_const 0 (ω ^ 2) c a b
  rw [hshift, slPruferPhase_zero_sq_eq_rescaledAngle hab.le hω (right_mem_Icc.mpr hab.le)]
  have harg : ω * (b - a) = ((k : ℤ) : ℝ) * Real.pi := by
    dsimp [ω]; rw [div_mul_cancel₀ _ hba.ne']; norm_cast
  rw [harg, slRescaledAngle_int_mul_pi (one_div_pos.mpr hω)]
  norm_cast

/-- **Exact interior nodal count for constant-potential Dirichlet eigenvalues**: for `a < b` and
`1 ≤ k`, `S` at `λ = c + (k * π / (b - a))^2` has exactly `k - 1` zeros in `Ioo a b`. -/
theorem ncard_setOf_mem_Ioo_slFundamentalS_const_eigenvalue {c a b : ℝ} {k : ℕ}
    (hab : a < b) (hk : 1 ≤ k) :
    {x ∈ Ioo a b |
      slFundamentalS (fun _ ↦ c) (c + ((k : ℝ) * Real.pi / (b - a)) ^ 2) a b x = 0}.ncard =
      k - 1 :=
  ncard_setOf_mem_Ioo_slFundamentalS_eq_zero hab (integrableOn_const (hs := measure_Icc_lt_top.ne))
    hk (slPruferPhase_const_eigenvalue_terminal hab hk)

end RescaledAngle

/-! ### 2. Sturm–Prüfer Comparison, Strict Spectral Monotonicity, and `λ → ±∞` Asymptotics -/

section ComparisonAndAsymptotics

private lemma abs_sin_sq_sub_sin_sq_le' (x y : ℝ) :
    |Real.sin x ^ 2 - Real.sin y ^ 2| ≤ |x - y| := by
  have hcx : Real.cos x ^ 2 = 1 - Real.sin x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
  have hcy : Real.cos y ^ 2 = 1 - Real.sin y ^ 2 := by linarith [Real.sin_sq_add_cos_sq y]
  have htrig : Real.sin x ^ 2 - Real.sin y ^ 2 = Real.sin (x + y) * Real.sin (x - y) := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination Real.sin y ^ 2 * hcx - Real.sin x ^ 2 * hcy
  rw [htrig, abs_mul]
  exact (mul_le_mul (Real.abs_sin_le_one _) Real.abs_sin_le_abs (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

private lemma prufer_duhamel_identity {q₁ q₂ : ℝ → ℝ} {lam₁ lam₂ a b x : ℝ}
    (hq₁ : IntegrableOn q₁ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b)) (hx : x ∈ Icc a b) :
    ∃ μ : ℝ → ℝ, ContinuousOn μ (Icc a b) ∧ (∀ t, 0 < μ t) ∧
      μ x * (slPruferPhase q₂ lam₂ a b x - slPruferPhase q₁ lam₁ a b x) =
        ∫ t in a..x, μ t * ((lam₂ - lam₁) + (q₁ t - q₂ t)) *
          Real.sin (slPruferPhase q₁ lam₁ a b t) ^ 2 := by
  have hab : a ≤ b := hx.1.trans hx.2
  let θ₁ := slPruferPhase q₁ lam₁ a b
  let θ₂ := slPruferPhase q₂ lam₂ a b
  let δ : ℝ → ℝ := fun t ↦ θ₂ t - θ₁ t
  let Q : ℝ → ℝ := fun t ↦ (Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2) / δ t
  let A : ℝ → ℝ := fun t ↦ (lam₂ - q₂ t - 1) * Q t
  have hθ₁_cont := continuousOn_slPruferPhase hab hq₁ lam₁
  have hθ₂_cont := continuousOn_slPruferPhase hab hq₂ lam₂
  have hQ_meas : AEStronglyMeasurable Q (volume.restrict (Icc a b)) :=
    (((Real.continuous_sin.comp_continuousOn hθ₂_cont).pow 2).sub
      ((Real.continuous_sin.comp_continuousOn hθ₁_cont).pow 2)).aestronglyMeasurable
      measurableSet_Icc |>.div₀ ((hθ₂_cont.sub hθ₁_cont).aestronglyMeasurable measurableSet_Icc)
  have hQ_le : ∀ t, |Q t| ≤ 1 := fun t ↦ by
    dsimp only [Q]
    by_cases hδ : δ t = 0
    · simp [hδ]
    · rw [abs_div, div_le_one (abs_pos.mpr hδ)]; exact abs_sin_sq_sub_sin_sq_le' (θ₂ t) (θ₁ t)
  have hcoeff_int : IntegrableOn (fun t ↦ lam₂ - q₂ t - 1) (Icc a b) :=
    ((integrableOn_const (hs := measure_Icc_lt_top.ne)).sub hq₂).sub
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hA_int : IntegrableOn A (Icc a b) := by
    refine hcoeff_int.norm.mono' (hcoeff_int.aestronglyMeasurable.mul hQ_meas) ?_
    filter_upwards with t
    simp only [A, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (hQ_le t) (abs_nonneg _)).trans_eq (mul_one _)
  have hA_iv : IntervalIntegrable A volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hA_int
  let μ : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in a..t, A s)
  have hμ_ac : AbsolutelyContinuousOnInterval μ a b :=
    (hA_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).neg.comp_of_contDiffAt
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hδ_ac : AbsolutelyContinuousOnInterval δ a b :=
    (absolutelyContinuousOnInterval_slPruferPhase hab hq₂ lam₂).sub
      (absolutelyContinuousOnInterval_slPruferPhase hab hq₁ lam₁)
  let Ψ : ℝ → ℝ := fun t ↦ μ t * δ t
  have hΨ_ac : AbsolutelyContinuousOnInterval Ψ a x :=
    (hμ_ac.mul hδ_ac).mono
      (by rw [uIcc_of_le hx.1, uIcc_of_le hab]; exact Icc_subset_Icc_right hx.2)
  refine ⟨μ, uIcc_of_le hab ▸ hμ_ac.continuousOn, fun t ↦ Real.exp_pos _, ?_⟩
  have hΨa : Ψ a = 0 := by simp [Ψ, δ, θ₁, θ₂]
  rw [show μ x * (θ₂ x - θ₁ x) = Ψ x - Ψ a by simp [Ψ, δ, hΨa], ← hΨ_ac.integral_deriv_eq_sub]
  refine (intervalIntegral.integral_congr_ae ?_).symm
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp
      (ae_hasDerivAt_slPruferPhase hab hq₁ lam₁),
    (ae_restrict_iff' measurableSet_Icc).mp (ae_hasDerivAt_slPruferPhase hab hq₂ lam₂),
    hA_iv.ae_hasDerivAt_integral] with t hθ₁t hθ₂t hAt htx
  have htb : t ∈ Icc a b := ⟨(uIoc_of_le hx.1 ▸ htx).1.le, (uIoc_of_le hx.1 ▸ htx).2.trans hx.2⟩
  have hdμ : HasDerivAt μ (-A t * μ t) t := by
    have hd_neg : HasDerivAt (fun u ↦ -∫ s in a..u, A s) (-A t) t :=
      (hAt (uIcc_of_le hab ▸ htb) a left_mem_uIcc).neg
    exact hd_neg.exp.congr_deriv (by dsimp only [μ]; ring)
  have hAδ : A t * δ t = (lam₂ - q₂ t - 1) * (Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2) := by
    dsimp only [A, Q]
    by_cases hδ : δ t = 0
    · have heq : θ₂ t = θ₁ t := sub_eq_zero.mp hδ
      simp [hδ, heq]
    · rw [mul_assoc, div_mul_cancel₀ _ hδ]
  have hdδ : HasDerivAt δ
      (A t * δ t + ((lam₂ - lam₁) + (q₁ t - q₂ t)) * Real.sin (θ₁ t) ^ 2) t := by
    refine ((hθ₂t htb).sub (hθ₁t htb)).congr_deriv ?_
    have hcos_diff : Real.cos (θ₂ t) ^ 2 - Real.cos (θ₁ t) ^ 2 =
        -(Real.sin (θ₂ t) ^ 2 - Real.sin (θ₁ t) ^ 2) := by
      linarith [Real.sin_sq_add_cos_sq (θ₂ t), Real.sin_sq_add_cos_sq (θ₁ t)]
    rw [hAδ]; linear_combination hcos_diff
  have hdΨ : HasDerivAt Ψ
      (μ t * ((lam₂ - lam₁) + (q₁ t - q₂ t)) * Real.sin (θ₁ t) ^ 2) t :=
    (hdμ.mul hdδ).congr_deriv (by ring)
  exact hdΨ.deriv.symm

/-- **Sturm–Prüfer comparison theorem**: if `q₂ ≤ᵐ q₁` on `Icc a b` and `lam₁ ≤ lam₂`, then
`slPruferPhase q₁ lam₁ a b x ≤ slPruferPhase q₂ lam₂ a b x` for every `x ∈ Icc a b`. -/
theorem slPruferPhase_le_slPruferPhase {q₁ q₂ : ℝ → ℝ} {lam₁ lam₂ a b x : ℝ}
    (hq₁ : IntegrableOn q₁ (Icc a b)) (hq₂ : IntegrableOn q₂ (Icc a b))
    (hq : q₂ ≤ᵐ[volume.restrict (Icc a b)] q₁) (hlam : lam₁ ≤ lam₂) (hx : x ∈ Icc a b) :
    slPruferPhase q₁ lam₁ a b x ≤ slPruferPhase q₂ lam₂ a b x := by
  obtain ⟨μ, _, hμ_pos, hduh⟩ := prufer_duhamel_identity hq₁ hq₂ hx
  have hnn : 0 ≤ ∫ t in a..x, μ t * ((lam₂ - lam₁) + (q₁ t - q₂ t)) *
      Real.sin (slPruferPhase q₁ lam₁ a b t) ^ 2 := by
    rw [intervalIntegral.integral_of_le hx.1]
    refine integral_nonneg_of_ae ?_
    have hq_ioc : ∀ᵐ t ∂volume.restrict (Ioc a x), q₂ t ≤ q₁ t :=
      ae_mono (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hx.2)) le_rfl)
        hq
    filter_upwards [hq_ioc] with t hqt
    exact mul_nonneg (mul_nonneg (hμ_pos t).le (by linarith)) (sq_nonneg _)
  rw [← hduh] at hnn
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnn (hμ_pos x))

/-- **Strict spectral monotonicity of `ODE.slPruferPhase` on `(a, b]`**: for fixed `q ∈ L¹([a, b])`,
`lam₁ < lam₂`, and `x ∈ Ioc a b`, `slPruferPhase q lam₁ a b x < slPruferPhase q lam₂ a b x`. -/
theorem slPruferPhase_lt_slPruferPhase_of_lt {q : ℝ → ℝ} {lam₁ lam₂ a b x : ℝ}
    (hq : IntegrableOn q (Icc a b)) (hlam : lam₁ < lam₂) (hx : x ∈ Ioc a b) :
    slPruferPhase q lam₁ a b x < slPruferPhase q lam₂ a b x := by
  have hab : a ≤ b := hx.1.le.trans hx.2
  obtain ⟨μ, hμ_cont, hμ_pos, hduh⟩ := prufer_duhamel_identity (lam₁ := lam₁) (lam₂ := lam₂) hq hq
    (Ioc_subset_Icc_self hx)
  let θ₁ := slPruferPhase q lam₁ a b
  let F : ℝ → ℝ := fun t ↦ μ t * (lam₂ - lam₁) * Real.sin (θ₁ t) ^ 2
  have hduh' : μ x * (slPruferPhase q lam₂ a b x - θ₁ x) = ∫ t in a..x, F t := by
    simpa only [F, θ₁, sub_self, add_zero] using hduh
  have hθ₁_cont := continuousOn_slPruferPhase hab hq lam₁
  have hF_cont : ContinuousOn F (Icc a b) :=
    (hμ_cont.mul continuousOn_const).mul ((Real.continuous_sin.comp_continuousOn hθ₁_cont).pow 2)
  have hF_iv : IntervalIntegrable F volume a x :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hx.1.le).mpr
      (hF_cont.integrableOn_Icc.mono_set (Icc_subset_Icc_right hx.2))
  have : (𝓝[Ioo a x] a).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
    rw [closure_Ioo hx.1.ne]; exact left_mem_Icc.mpr hx.1.le
  have hlim_a : Tendsto θ₁ (𝓝[Ioo a x] a) (𝓝 0) := by
    simpa only [θ₁, slPruferPhase_initial] using
      ((hθ₁_cont a (left_mem_Icc.mpr hab)).mono
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hx.2))).tendsto
  obtain ⟨c, hc_mem, hc_lt⟩ := ((eventually_mem_nhdsWithin (a := a) (s := Ioo a x)).and
    (hlim_a.eventually (Iio_mem_nhds Real.pi_pos))).exists
  have hθc_lt_pi : ∀ t ∈ Ioo a c, θ₁ t < Real.pi := fun t ht ↦ by
    by_contra! hge
    obtain ⟨s, hs, hθs⟩ := intermediate_value_Icc ht.1.le
      (hθ₁_cont.mono (Icc_subset_Icc_right (ht.2.le.trans (hc_mem.2.le.trans hx.2))))
      ⟨by simpa [θ₁] using Real.pi_pos.le, hge⟩
    have hgt : Real.pi < θ₁ c := by
      simpa using slPruferPhase_gt_of_eq_nat_mul_pi (k := 1) hq
        ⟨hs.1, hs.2.trans (ht.2.le.trans (hc_mem.2.le.trans hx.2))⟩
        (by simpa using hθs) ⟨hs.2.trans_lt ht.2, hc_mem.2.le.trans hx.2⟩
    exact hc_lt.not_ge hgt.le
  have hF_pos_on : ∀ t ∈ Ioo a c, 0 < F t := fun t ht ↦ by
    have hθ_pos : 0 < θ₁ t :=
      slPruferPhase_pos_of_mem_Ioc hq ⟨ht.1, ht.2.le.trans (hc_mem.2.le.trans hx.2)⟩
    exact mul_pos (mul_pos (hμ_pos t) (sub_pos.mpr hlam))
      (pow_pos (Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθc_lt_pi t ht)) 2)
  have hint_c : 0 < ∫ t in a..c, F t :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (hF_iv.mono_set (uIcc_of_le hc_mem.1.le ▸ uIcc_of_le hx.1.le ▸
        Icc_subset_Icc_right hc_mem.2.le)) hF_pos_on hc_mem.1
  have hint_x : 0 < ∫ t in a..x, F t := hint_c.trans_le
    (intervalIntegral.integral_mono_interval le_rfl hc_mem.1.le hc_mem.2.le
      (Eventually.of_forall fun t ↦ mul_nonneg (mul_nonneg (hμ_pos t).le (sub_pos.mpr hlam).le)
        (sq_nonneg _)) hF_iv)
  rw [← hduh'] at hint_x
  exact sub_pos.mp (pos_of_mul_pos_right hint_x (hμ_pos x).le)

/-- Strict monotonicity of `lam ↦ slPruferPhase q lam a b x` at any `x ∈ Ioc a b`. -/
theorem strictMono_slPruferPhase_of_mem_Ioc {q : ℝ → ℝ} {a b x : ℝ}
    (hq : IntegrableOn q (Icc a b)) (hx : x ∈ Ioc a b) :
    StrictMono (fun lam ↦ slPruferPhase q lam a b x) :=
  fun _ _ hlt ↦ slPruferPhase_lt_slPruferPhase_of_lt hq hlt hx

/-- **Strict spectral monotonicity of the terminal Prüfer phase** `lam ↦ slPruferPhase q lam a b b`
whenever `a < b` and `IntegrableOn q (Icc a b)`. -/
theorem strictMono_slPruferPhase_terminal {q : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    StrictMono (fun lam ↦ slPruferPhase q lam a b b) :=
  strictMono_slPruferPhase_of_mem_Ioc hq ⟨hab, le_rfl⟩

/-- **Quantitative high-energy lower bound on the terminal Prüfer phase**: for `a ≤ b`,
`q ∈ L¹([a, b])`, and `lam > 0`,
`√lam * (b - a) - (∫ t in Icc a b, |q t|) / √lam - π ≤ slPruferPhase q lam a b b`. -/
theorem sqrt_mul_sub_le_slPruferPhase {q : ℝ → ℝ} {lam a b : ℝ}
    (hab : a ≤ b) (hq : IntegrableOn q (Icc a b)) (hlam : 0 < lam) :
    Real.sqrt lam * (b - a) - (∫ t in Icc a b, |q t|) / Real.sqrt lam - Real.pi ≤
      slPruferPhase q lam a b b := by
  let ω := Real.sqrt lam
  have hω : 0 < ω := Real.sqrt_pos.mpr hlam
  have hω_sq : ω ^ 2 = lam := Real.sq_sqrt hlam.le
  let θ := slPruferPhase q lam a b
  let φ : ℝ → ℝ := slRescaledAngle ω ∘ θ
  have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
    (absolutelyContinuousOnInterval_slPruferPhase hab hq lam).comp_of_contDiffAt
      fun _ _ ↦ (contDiff_one_slRescaledAngle hω).contDiffAt
  have hq_abs : IntegrableOn (fun t ↦ |q t|) (Icc a b) :=
    hq.norm.congr (Eventually.of_forall fun t ↦ Real.norm_eq_abs (q t))
  have hdom_iv : IntervalIntegrable (fun t ↦ ω - |q t| / ω) volume a b :=
    intervalIntegrable_const.sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hq_abs.div_const ω))
  have hae_ge : (fun t ↦ ω - |q t| / ω) ≤ᵐ[volume.restrict (Icc a b)] deriv φ := by
    filter_upwards [ae_hasDerivAt_slPruferPhase hab hq lam] with t hθt
    have hdφ := (hasDerivAt_slRescaledAngle hω (θ t)).comp t hθt
    rw [hdφ.deriv]
    have hD_pos := slAngleDenom_pos hω (θ t)
    have hD_ne : Real.cos (θ t) ^ 2 + ω ^ 2 * Real.sin (θ t) ^ 2 ≠ 0 := hD_pos.ne'
    have hrew : ω / slAngleDenom ω (θ t) *
        (Real.cos (θ t) ^ 2 + (lam - q t) * Real.sin (θ t) ^ 2) =
        ω - q t * (ω * Real.sin (θ t) ^ 2 / slAngleDenom ω (θ t)) := by
      rw [show lam - q t = ω ^ 2 - q t by rw [← hω_sq]]
      dsimp only [slAngleDenom] at hD_ne ⊢
      field_simp [hD_ne]; ring
    rw [hrew]
    have hfrac_nn : 0 ≤ ω * Real.sin (θ t) ^ 2 / slAngleDenom ω (θ t) :=
      div_nonneg (mul_nonneg hω.le (sq_nonneg _)) hD_pos.le
    have hfrac_le : ω * Real.sin (θ t) ^ 2 / slAngleDenom ω (θ t) ≤ 1 / ω := by
      rw [div_le_div_iff₀ hD_pos hω]
      dsimp only [slAngleDenom]; nlinarith [sq_nonneg (Real.cos (θ t))]
    have hq_le : q t * (ω * Real.sin (θ t) ^ 2 / slAngleDenom ω (θ t)) ≤ |q t| / ω :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_of_nonneg hfrac_nn]
        exact (mul_le_mul_of_nonneg_left hfrac_le (abs_nonneg _)).trans_eq
          (div_eq_mul_one_div |q t| ω).symm
    linarith
  have hint_le : (∫ t in a..b, (ω - |q t| / ω)) ≤ φ b - φ a := by
    rw [← hφ_ac.integral_deriv_eq_sub]
    exact intervalIntegral.integral_mono_ae_restrict hab hdom_iv hφ_ac.intervalIntegrable_deriv
      hae_ge
  have hint_eval : (∫ t in a..b, (ω - |q t| / ω)) =
      ω * (b - a) - (∫ t in Icc a b, |q t|) / ω := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hq_abs.div_const ω)),
      intervalIntegral.integral_const, smul_eq_mul, mul_comm (b - a),
      intervalIntegral.integral_div, intervalIntegral.integral_of_le hab,
      ← integral_Icc_eq_integral_Ioc]
  have hφa : φ a = 0 := by simp [φ, θ, slRescaledAngle_zero]
  have habs := abs_slRescaledAngle_sub_le_pi hω (θ b)
  rw [abs_le] at habs
  dsimp only [φ, Function.comp_apply] at hint_le hφa
  dsimp only [θ, ω] at hint_le hint_eval hφa habs
  linarith [hint_le, hint_eval, hφa, habs.2]

/-- **High-energy spectral asymptotics (`lam → +∞`)**: for `a < b` and `q ∈ L¹([a, b])`,
`Tendsto (fun lam ↦ slPruferPhase q lam a b b) atTop atTop`. -/
theorem tendsto_slPruferPhase_atTop {q : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    Tendsto (fun lam ↦ slPruferPhase q lam a b b) atTop atTop := by
  have hba : 0 < b - a := sub_pos.mpr hab
  let Q : ℝ := ∫ t in Icc a b, |q t|
  have h1 : Tendsto (fun lam : ℝ ↦ Real.sqrt lam * (b - a)) atTop atTop :=
    Real.tendsto_sqrt_atTop.atTop_mul_const hba
  have h2 : Tendsto (fun lam : ℝ ↦ Q / Real.sqrt lam) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hlo : Tendsto (fun lam : ℝ ↦ Real.sqrt lam * (b - a) - Q / Real.sqrt lam - Real.pi)
      atTop atTop :=
    (h1.atTop_add h2.neg).atTop_add tendsto_const_nhds
  exact tendsto_atTop_mono' atTop
    ((eventually_gt_atTop 0).mono fun lam hlam ↦ sqrt_mul_sub_le_slPruferPhase hab.le hq hlam) hlo

/-- **Low-energy spectral asymptotics (`lam → -∞`)**: for `a < b` and `q ∈ L¹([a, b])`,
`Tendsto (fun lam ↦ slPruferPhase q lam a b b) atBot (𝓝 0)`. -/
theorem tendsto_slPruferPhase_atBot {q : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hq : IntegrableOn q (Icc a b)) :
    Tendsto (fun lam ↦ slPruferPhase q lam a b b) atBot (𝓝 0) := by
  let Q : ℝ := ∫ t in Icc a b, |q t|
  have hQ_nn : 0 ≤ Q := integral_nonneg fun _ ↦ abs_nonneg _
  have hcos38_pos : 0 < Real.cos (3 * Real.pi / 8) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  let lam_cut : ℝ := -((8 * Q / Real.pi + 1) ^ 2)
  have hmain : ∀ lam < lam_cut,
      slPruferPhase q lam a b b ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
        0 ≤ Real.sin (slPruferPhase q lam a b b) ∧
        Real.sin (slPruferPhase q lam a b b) ≤
          1 / (Real.sqrt (-lam) * Real.cos (3 * Real.pi / 8)) := by
    intro lam hlam_lt
    have hlam_neg : lam < 0 := hlam_lt.trans_le (neg_nonpos.mpr (sq_nonneg _))
    let κ := Real.sqrt (-lam)
    have hκ_gt : 8 * Q / Real.pi + 1 < κ := by
      have hpos : 0 ≤ 8 * Q / Real.pi + 1 := by positivity
      rw [← Real.sqrt_sq hpos]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by dsimp [lam_cut] at hlam_lt; linarith)
    have hκ : 0 < κ := (by positivity : (0 : ℝ) < 8 * Q / Real.pi + 1).trans hκ_gt
    have hκ_sq : κ ^ 2 = -lam := Real.sq_sqrt (neg_pos.mpr hlam_neg).le
    have hQκ_lt : Q / κ < Real.pi / 8 := by
      rw [div_lt_div_iff₀ hκ (by positivity)]
      have hlt_pi := (div_lt_iff₀ Real.pi_pos).mp (by linarith : 8 * Q / Real.pi < κ)
      linarith
    let θ := slPruferPhase q lam a b
    let φ : ℝ → ℝ := slRescaledAngle κ ∘ θ
    have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
      (absolutelyContinuousOnInterval_slPruferPhase hab.le hq lam).comp_of_contDiffAt
        fun _ _ ↦ (contDiff_one_slRescaledAngle hκ).contDiffAt
    have hφ_cont : ContinuousOn φ (Icc a b) := uIcc_of_le hab.le ▸ hφ_ac.continuousOn
    have hφa : φ a = 0 := by simp [φ, θ, slRescaledAngle_zero]
    have hφb_le : φ b ≤ 3 * Real.pi / 8 := by
      by_contra! hgt
      let S₂ : Set ℝ := Icc a b ∩ φ ⁻¹' Ici (3 * Real.pi / 8)
      have hS₂_cl : IsClosed S₂ :=
        hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
      have hS₂_bdd : BddBelow S₂ := ⟨a, fun s hs ↦ hs.1.1⟩
      let t₂ : ℝ := sInf S₂
      have ht₂_mem : t₂ ∈ S₂ := hS₂_cl.csInf_mem ⟨b, right_mem_Icc.mpr hab.le, hgt.le⟩ hS₂_bdd
      have ha_lt_t₂ : a < t₂ := ht₂_mem.1.1.lt_of_ne fun heq ↦ by
        linarith [show 3 * Real.pi / 8 ≤ φ a from heq ▸ ht₂_mem.2, Real.pi_pos]
      have hlt_t₂ : ∀ s ∈ Ico a t₂, φ s < 3 * Real.pi / 8 := fun s hs ↦ by
        by_contra! hs_ge
        exact hs.2.not_ge (csInf_le hS₂_bdd ⟨⟨hs.1, hs.2.le.trans ht₂_mem.1.2⟩, hs_ge⟩)
      have : (𝓝[Ioo a t₂] t₂).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
        rw [closure_Ioo ha_lt_t₂.ne]; exact right_mem_Icc.mpr ha_lt_t₂.le
      have hφ_t₂ : φ t₂ = 3 * Real.pi / 8 := le_antisymm
        (le_of_tendsto (((hφ_cont t₂ ht₂_mem.1).mono (s := Ioo a t₂) fun s hs ↦
          ⟨hs.1.le, hs.2.le.trans ht₂_mem.1.2⟩).tendsto)
          (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioo a t₂) ↦
            (hlt_t₂ s ⟨hs.1.le, hs.2⟩).le)) ht₂_mem.2
      let S₁ : Set ℝ := Icc a t₂ ∩ φ ⁻¹' Iic (Real.pi / 4)
      have hS₁_cl : IsClosed S₁ :=
        (hφ_cont.mono (Icc_subset_Icc_right ht₂_mem.1.2)).preimage_isClosed_of_isClosed
          isClosed_Icc isClosed_Iic
      have hS₁_bdd : BddAbove S₁ := ⟨t₂, fun s hs ↦ hs.1.2⟩
      let t₁ : ℝ := sSup S₁
      have ht₁_mem : t₁ ∈ S₁ := hS₁_cl.csSup_mem
        ⟨a, left_mem_Icc.mpr ha_lt_t₂.le, by change φ a ≤ Real.pi / 4; rw [hφa]; positivity⟩
        hS₁_bdd
      have ht₁_lt_t₂ : t₁ < t₂ := ht₁_mem.1.2.lt_of_ne fun heq ↦ by
        linarith [show φ t₂ ≤ Real.pi / 4 from heq ▸ ht₁_mem.2, Real.pi_pos]
      have hgt_t₁ : ∀ s ∈ Ioc t₁ t₂, Real.pi / 4 < φ s := fun s hs ↦ by
        by_contra! hs_le
        exact hs.1.not_ge (le_csSup hS₁_bdd ⟨⟨ht₁_mem.1.1.trans hs.1.le, hs.2⟩, hs_le⟩)
      have : (𝓝[Ioo t₁ t₂] t₁).NeBot := mem_closure_iff_nhdsWithin_neBot.mp <| by
        rw [closure_Ioo ht₁_lt_t₂.ne]; exact left_mem_Icc.mpr ht₁_lt_t₂.le
      have hφ_t₁ : φ t₁ = Real.pi / 4 := le_antisymm ht₁_mem.2
        (ge_of_tendsto (((hφ_cont t₁ ⟨ht₁_mem.1.1, ht₁_mem.1.2.trans ht₂_mem.1.2⟩).mono
          (s := Ioo t₁ t₂) fun s hs ↦
          ⟨ht₁_mem.1.1.trans hs.1.le, hs.2.le.trans ht₂_mem.1.2⟩).tendsto)
          (eventually_nhdsWithin_of_forall fun s (hs : s ∈ Ioo t₁ t₂) ↦
            (hgt_t₁ s ⟨hs.1, hs.2.le⟩).le))
      have hband : ∀ s ∈ Icc t₁ t₂, φ s ∈ Icc (Real.pi / 4) (3 * Real.pi / 8) := fun s hs ↦
        ⟨hs.1.eq_or_lt.elim (fun h ↦ h ▸ hφ_t₁.ge) (fun h ↦ (hgt_t₁ s ⟨h, hs.2⟩).le),
         hs.2.eq_or_lt.elim (fun h ↦ h ▸ hφ_t₂.le)
           (fun h ↦ (hlt_t₂ s ⟨ht₁_mem.1.1.trans hs.1, h⟩).le)⟩
      have hφ_ac_sub : AbsolutelyContinuousOnInterval φ t₁ t₂ :=
        hφ_ac.mono (by rw [uIcc_of_le ht₁_lt_t₂.le, uIcc_of_le hab.le]
                       exact Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2)
      have hae_le : deriv φ ≤ᵐ[volume.restrict (Icc t₁ t₂)] fun s ↦ |q s| / κ := by
        have hae_ab := ae_mono
          (Measure.restrict_mono (Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2) le_rfl)
          (ae_hasDerivAt_slPruferPhase hab.le hq lam)
        filter_upwards [hae_ab, ae_restrict_mem measurableSet_Icc] with s hθs hs_t
        have hdφ := (hasDerivAt_slRescaledAngle hκ (θ s)).comp s hθs
        rw [hdφ.deriv]
        obtain ⟨hcosφ, hsinφ⟩ := cos_and_sin_slRescaledAngle hκ (θ s)
        have hD_pos := slAngleDenom_pos hκ (θ s)
        have hD_ne : Real.cos (θ s) ^ 2 + κ ^ 2 * Real.sin (θ s) ^ 2 ≠ 0 := hD_pos.ne'
        have hrew : κ / slAngleDenom κ (θ s) *
            (Real.cos (θ s) ^ 2 + (lam - q s) * Real.sin (θ s) ^ 2) =
            κ * (Real.cos (φ s) ^ 2 - Real.sin (φ s) ^ 2) -
              (q s / κ) * Real.sin (φ s) ^ 2 := by
          dsimp only [φ, Function.comp_apply]
          rw [hcosφ, hsinφ, div_pow, div_pow, Real.sq_sqrt hD_pos.le]
          dsimp only [slAngleDenom, θ] at hD_ne ⊢
          have hlam_eq : lam = -κ ^ 2 := by linarith [hκ_sq]
          rw [hlam_eq]; field_simp [hD_ne, hκ.ne']; ring
        rw [hrew]
        have hmem_φ := hband s hs_t
        have hcos2 : Real.cos (φ s) ^ 2 - Real.sin (φ s) ^ 2 ≤ 0 := by
          rw [← Real.cos_two_mul']
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hmem_φ.1])
            (by linarith [hmem_φ.2, Real.pi_pos])
        have hq_term : -(q s / κ) * Real.sin (φ s) ^ 2 ≤ |q s| / κ :=
          (le_abs_self _).trans <| by
            rw [abs_mul, abs_neg, abs_div, abs_of_pos hκ,
              abs_of_nonneg (sq_nonneg (Real.sin (φ s)))]
            exact (mul_le_mul_of_nonneg_left (Real.sin_sq_le_one _)
              (div_nonneg (abs_nonneg _) hκ.le)).trans_eq (mul_one _)
        nlinarith [hκ, hcos2, hq_term]
      have hq_abs : IntegrableOn (fun s ↦ |q s|) (Icc a b) :=
        hq.norm.congr (Eventually.of_forall fun s ↦ Real.norm_eq_abs (q s))
      have hq_div_int : IntegrableOn (fun s ↦ |q s| / κ) (Icc a b) := hq_abs.div_const κ
      have hdom_iv : IntervalIntegrable (fun s ↦ |q s| / κ) volume t₁ t₂ :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht₁_lt_t₂.le).mpr
          (hq_div_int.mono_set (Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2))
      have hint_diff : φ t₂ - φ t₁ ≤ ∫ s in t₁..t₂, |q s| / κ := by
        rw [← hφ_ac_sub.integral_deriv_eq_sub]
        exact intervalIntegral.integral_mono_ae_restrict ht₁_lt_t₂.le
          hφ_ac_sub.intervalIntegrable_deriv hdom_iv hae_le
      have hint_Q : (∫ s in t₁..t₂, |q s| / κ) ≤ Q / κ := by
        rw [intervalIntegral.integral_div]
        refine div_le_div_of_nonneg_right ?_ hκ.le
        rw [intervalIntegral.integral_of_le ht₁_lt_t₂.le]
        exact setIntegral_mono_set hq_abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₁_mem.1.1 ht₂_mem.1.2)).eventuallySubset)
      linarith [hφ_t₁, hφ_t₂, hint_diff, hint_Q, hQκ_lt]
    have hθb_pos : 0 < θ b := slPruferPhase_pos_of_mem_Ioc hq ⟨hab, le_rfl⟩
    have hθb_lt : θ b < Real.pi / 2 := by
      by_contra! hge
      have hmono_b := (strictMono_slRescaledAngle hκ).monotone hge
      rw [slRescaledAngle_pi_div_two hκ] at hmono_b
      dsimp [φ] at hφb_le
      linarith [Real.pi_pos]
    have hφb_pos : 0 < φ b := by
      simpa only [φ, Function.comp_apply, slRescaledAngle_zero] using
        strictMono_slRescaledAngle hκ hθb_pos
    have hcos_φb : Real.cos (3 * Real.pi / 8) ≤ Real.cos (φ b) :=
      Real.cos_le_cos_of_nonneg_of_le_pi hφb_pos.le (by linarith [Real.pi_pos]) hφb_le
    obtain ⟨hcosφ, hsinφ⟩ := cos_and_sin_slRescaledAngle hκ (θ b)
    have hR_pos : 0 < Real.sqrt (slAngleDenom κ (θ b)) :=
      Real.sqrt_pos.mpr (slAngleDenom_pos hκ (θ b))
    have hcross : κ * Real.cos (φ b) * Real.sin (θ b) = Real.sin (φ b) * Real.cos (θ b) := by
      dsimp only [φ, Function.comp_apply]; rw [hcosφ, hsinφ]; field_simp [hR_pos.ne']
    have hsinθ_nn : 0 ≤ Real.sin (θ b) :=
      (Real.sin_pos_of_pos_of_lt_pi hθb_pos (by linarith [Real.pi_pos])).le
    have hprod_le : Real.sin (φ b) * Real.cos (θ b) ≤ 1 :=
      (mul_le_mul (Real.sin_le_one _) (Real.cos_le_one _)
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθb_lt⟩).le zero_le_one).trans_eq
        (mul_one 1)
    have hsinθ_le : Real.sin (θ b) ≤ 1 / (κ * Real.cos (3 * Real.pi / 8)) := by
      rw [le_div_iff₀ (mul_pos hκ hcos38_pos)]
      calc Real.sin (θ b) * (κ * Real.cos (3 * Real.pi / 8))
          ≤ Real.sin (θ b) * (κ * Real.cos (φ b)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcos_φb hκ.le) hsinθ_nn
        _ = κ * Real.cos (φ b) * Real.sin (θ b) := by ring
        _ = Real.sin (φ b) * Real.cos (θ b) := hcross
        _ ≤ 1 := hprod_le
    exact ⟨⟨by linarith [Real.pi_pos], hθb_lt.le⟩, hsinθ_nn, hsinθ_le⟩
  have hsin_lim : Tendsto (fun lam ↦ Real.sin (slPruferPhase q lam a b b)) atBot (𝓝 0) := by
    have hsqrt_bot : Tendsto (fun lam : ℝ ↦ Real.sqrt (-lam)) atBot atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_neg_atBot_atTop
    have hrhs_lim : Tendsto (fun lam : ℝ ↦ 1 / (Real.sqrt (-lam) * Real.cos (3 * Real.pi / 8)))
        atBot (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hsqrt_bot.atTop_mul_const hcos38_pos)
    exact squeeze_zero' ((eventually_lt_atBot lam_cut).mono fun lam h ↦ (hmain lam h).2.1)
      ((eventually_lt_atBot lam_cut).mono fun lam h ↦ (hmain lam h).2.2) hrhs_lim
  have harcsin_lim : Tendsto (Real.arcsin ∘ fun lam ↦ Real.sin (slPruferPhase q lam a b b))
      atBot (𝓝 0) := by
    rw [← Real.arcsin_zero]; exact (Real.continuous_arcsin.tendsto 0).comp hsin_lim
  exact harcsin_lim.congr' ((eventually_lt_atBot lam_cut).mono fun lam h ↦
    Real.arcsin_sin (hmain lam h).1.1 (hmain lam h).1.2)

/-- **Hypothesis-sharpness / negative witness**: at the initial endpoint `x = a`,
`lam ↦ slPruferPhase 0 lam 0 1 0` is identically `0` and therefore NOT strictly monotone
(showing `x ∈ Ioc a b` in `ODE.strictMono_slPruferPhase_of_mem_Ioc` cannot be weakened to
`x ∈ Icc a b`). -/
theorem not_strictMono_slPruferPhase_initial :
    ¬ StrictMono (fun lam ↦ slPruferPhase 0 lam 0 1 0) := by
  intro hsm
  have hlt := hsm zero_lt_one
  simp at hlt

end ComparisonAndAsymptotics

end ODE
