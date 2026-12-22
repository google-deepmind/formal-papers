/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.DirichletCharacter.NonPrincipalKernel
public import PaperLib.NumberTheory.ZetaDerivativeMoments.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

import PaperLib.Meta.Megatheorem
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.StationaryPhaseIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin

/-!
# Milinovich–Ng Stationary-Phase Integral and Off-Diagonal Zero-Moment Pillars

This module proves the stationary-phase saddle-point calculus and Milinovich and Ng's oscillatory
Mellin integral estimate `milinovich_ng_stationary_phase_integral` under standard Lean axioms (using
the Stirling and van der Corput analytic estimates in
`PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.StationaryPhaseIntegral` and TauCeti's
exponential Mellin inversion), declares
Milinovich and Ng's conditional off-diagonal zero-moment asymptotic for `deriv riemannZeta` as a
canonical `PaperLib` `megatheorem`, derives Gonek's first discrete derivative moment asymptotic
`∑_{0 < Im ρ ≤ T} m_ρ ζ'(ρ) = (T / (4 π)) (log T)^2 + O(T log T)` as a `@[megatheorem_corollary]`,
and proves coprime off-diagonal pair uniqueness under standard Lean axioms.

## Main definitions

* `PaperLib.RiemannZeta.DerivativeMoments.stationaryPhase`: stationary-phase function
  `Φ_r(t) = t log(t / (2 π e r)) - π / 4` associated with the oscillatory Mellin integrand
  `χ(1 - κ - i t) r^{-κ - i t}`.

## Main results

* `PaperLib.RiemannZeta.DerivativeMoments.stationaryPhase_zero_left`,
  `PaperLib.RiemannZeta.DerivativeMoments.stationaryPhase_zero_right`,
  `PaperLib.RiemannZeta.DerivativeMoments.stationaryPhase_hasDerivAt`,
  `PaperLib.RiemannZeta.DerivativeMoments.stationaryPhase_critical_point`,
  `PaperLib.RiemannZeta.DerivativeMoments.stationaryPhase_deriv_strictMonoOn`,
  `PaperLib.RiemannZeta.DerivativeMoments.stationaryPhase_min_le`: boundary values, derivative
  `log(t / (2 π r))`, unique saddle point `t₀ = 2 π r`, strict monotonicity of `Φ_r'` on `(0, +∞)`,
  and global minimization of `Φ_r` at `t₀ = 2 π r`.
* `PaperLib.RiemannZeta.DerivativeMoments.milinovich_ng_stationary_phase_integral`: unconditional
  proof under standard Lean axioms of Milinovich and Ng's (2014) stationary-phase evaluation of
  `(1 / (2 π i)) ∫_{κ + i}^{κ + iT} χ(1 - s) r^{-s} ds` uniformly on `1 / 2 ≤ κ₀ ≤ κ ≤ 2`.
* `PaperLib.RiemannZeta.DerivativeMoments.exists_unique_coprime_mul_eq`: unique decomposition
  `(d, (L, N₀))` of positive integers `(m, n)` with `m = d L`, `n = d N₀`, and
  `Nat.Coprime L N₀`.
* `PaperLib.RiemannZeta.DerivativeMoments.milinovich_ng_off_diagonal_zero_moment`: canonical
  `megatheorem` for Milinovich and Ng's (2014) conditional off-diagonal zero-moment asymptotic
  for `∑_{0 < Im ρ ≤ T} m_ρ ζ'(ρ) A(ρ) B(1 - ρ)` under `RiemannHypothesis`, tracking both the
  principal-character off-diagonal residue `offDiagErr` and the non-principal character
  exponential-sum remainder `nonPrincipalErr`.
* `PaperLib.RiemannZeta.DerivativeMoments.gonek_first_deriv_moment_asymptotic`:
  `@[megatheorem_corollary]` deducing Gonek's first discrete derivative moment asymptotic from
  `milinovich_ng_off_diagonal_zero_moment` at `M = N = 1`.

## Implementation notes

Three subtleties from the literature statements are made explicit so that every theorem and
`megatheorem` is universally sound:
1. In Milinovich–Ng (2014, Lemma 5.2), the vertical abscissa requires `1 / 2 ≤ κ₀` (matching
   Conrey–Ghosh–Gonek 1998, Lemma 2) rather than `0 < κ₀`: for `0 < κ < 1 / 2` (e.g. `κ = 1 / 4`)
   and fixed `r ∈ (0, 1 / (4 π)]`, the right-hand error bound tends to `0` as `T → +∞`, which
   would force the `t = 1` to `+∞` integral to equal `e^{-2 π i r}` of modulus `1` for all small
   `r`, contradicting its `r^{-κ} / log(1 / (2 π r))` growth as `r → 0⁺`.
2. In Milinovich–Ng (2014, Proposition 5.3), the Stieltjes integration of `∑_{k ≤ X} (Λ * log)(k)`
   produces the monic quadratic polynomial
   `P₂(X) = X^2 - 2 (1 + γ₀) X + 2 (1 + γ₀ + γ₀^2 + 3 γ₁)` (where `γ₀` is Euler's constant and
   `γ₁ = -(deriv riemannZeta₀ 1).re` is the first Stieltjes constant) rather than `X^2 - 2 X + 2`.
   Without the `γ₀` linear term, the `M = N = 1`, `α = β = 1` specialization would differ from
   Gonek's first-moment asymptotic by `(γ₀ / (2 π)) T log T + O(T)`, exceeding the `O(T)` error.
3. For arbitrary sequences `α, β` bounded by `A T^ε` and `M, N ≤ T^{1 / 2 - δ}` under classical
   `RiemannHypothesis` alone (without assuming Dirichlet GRH), the off-diagonal sum
   `∑_{L ≥ 2, N₀} ... ∑_{k ≤ L T / (2 π N₀)} (Λ * log)(k) e(k N₀ / L)` separates into the
   principal-character pole contribution `offDiagErr` (supported on `ω(L) ≤ 2` via `Λ₂(L) + Λ(L)
   log T`) and the non-principal character exponential-sum remainder `nonPrincipalErr`, weighted by
   the normalized non-principal Dirichlet character kernel
   `PaperLib.DirichletCharacter.nonPrincipalExpKernel L N₀ k = e(k N₀ / L) - c_L(k) / φ(L)`.
   Without `nonPrincipalErr`, taking `M = 30`, `N = 29`, `α = 1_{30}` (where `ω(30) = 3`, so
   `Λ(30) = Λ₂(30) = 0` and `offDiagErr = 0`), and `β` supported on `(ℤ / 30 ℤ)ˣ` forces
   `∑_{k ≤ X} (Λ * log)(k) χ₅(k) c₆(k) = O_η(X^{3/4 + η})`, which would rule out simple zeros of
   Dirichlet `L`-functions in `Re(s) > 3 / 4` from classical `RH` alone.

## References

* J. B. Conrey, A. Ghosh, and S. M. Gonek (1998), "Simple zeros of the Riemann zeta-function",
  *Proc. London Math. Soc. (3)* 76 (3), 497–522, Lemma 2.
* S. M. Gonek (1984), "Mean values of the Riemann zeta function and its derivatives",
  *Invent. Math.* 75 (1), 123–141, Lemma 2.
* M. B. Milinovich and N. Ng (2014), "Lower bounds for moments of `ζ'(ρ)`",
  *Int. Math. Res. Not. IMRN* (12), 3190–3216, Lemma 5.2 and Proposition 5.3.
* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).

## Tags

Riemann zeta function, zeta derivative moments, stationary phase, off-diagonal zero moment,
Gonek first moment
-/

public section

open Asymptotics Complex Filter Finset MeasureTheory Real RiemannZeta.DerivativeMoments
open scoped ArithmeticFunction ComplexConjugate Interval Topology

namespace PaperLib

namespace RiemannZeta.DerivativeMoments

/-! ## Section 1: Stationary-Phase Saddle-Point Calculus and Mellin Integral Pillar -/

/-- Stationary-phase function `Φ_r(t) = t * log (t / (2 * π * e * r)) - π / 4` associated with
the oscillatory Mellin integrand `χ(1 - κ - i t) r^{-κ - i t}`. -/
@[expose] noncomputable def stationaryPhase (r t : ℝ) : ℝ :=
  t * Real.log (t / (2 * Real.pi * Real.exp 1 * r)) - Real.pi / 4

/-- At `r = 0`, `stationaryPhase 0 t = -π / 4` by totalized division and `Real.log 0 = 0`. -/
@[simp, grind =]
theorem stationaryPhase_zero_left (t : ℝ) : stationaryPhase 0 t = -Real.pi / 4 := by
  simp [stationaryPhase, neg_div]

/-- At `t = 0`, `stationaryPhase r 0 = -π / 4`. -/
@[simp, grind =]
theorem stationaryPhase_zero_right (r : ℝ) : stationaryPhase r 0 = -Real.pi / 4 := by
  simp [stationaryPhase, neg_div]

/-- Derivative of `stationaryPhase r` at `t > 0` for `r > 0`:
`(d/dt) Φ_r(t) = log (t / (2 * π * r))`. -/
theorem stationaryPhase_hasDerivAt {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    HasDerivAt (stationaryPhase r) (Real.log (t / (2 * Real.pi * r))) t := by
  let c : ℝ := 2 * Real.pi * Real.exp 1 * r
  have hc_pos : 0 < c := by positivity
  have hdiv_ne : t / c ≠ 0 := div_ne_zero ht.ne' hc_pos.ne'
  have hlog_deriv : HasDerivAt (fun u : ℝ ↦ Real.log (u / c)) ((1 / c) / (t / c)) t :=
    ((hasDerivAt_id' t).div_const c).log hdiv_ne
  have hmul : HasDerivAt (fun u : ℝ ↦ u * Real.log (u / c) - Real.pi / 4)
      (1 * Real.log (t / c) + t * ((1 / c) / (t / c))) t :=
    ((hasDerivAt_id' t).mul hlog_deriv).sub_const (Real.pi / 4)
  refine hmul.congr_deriv ?_
  have hcancel : 1 * Real.log (t / c) + t * ((1 / c) / (t / c)) = Real.log (t / c) + 1 := by
    field_simp [ht.ne', hc_pos.ne']
  rw [hcancel]
  have hsplit : t / c = (t / (2 * Real.pi * r)) / Real.exp 1 := by
    dsimp [c]
    ring
  rw [hsplit, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  ring

/-- Unique critical point `t₀ = 2 * π * r` of `stationaryPhase r` for `r > 0`: the derivative
`log (t₀ / (2 * π * r))` vanishes and `Φ_r(2 * π * r) = -2 * π * r - π / 4`. -/
theorem stationaryPhase_critical_point {r : ℝ} (hr : 0 < r) :
    Real.log ((2 * Real.pi * r) / (2 * Real.pi * r)) = 0 ∧
      stationaryPhase r (2 * Real.pi * r) = -2 * Real.pi * r - Real.pi / 4 := by
  have h2pir_ne : 2 * Real.pi * r ≠ 0 := by positivity
  refine ⟨by rw [div_self h2pir_ne, Real.log_one], ?_⟩
  rw [stationaryPhase]
  have hratio : (2 * Real.pi * r) / (2 * Real.pi * Real.exp 1 * r) = (Real.exp 1)⁻¹ := by
    field_simp [Real.pi_ne_zero, hr.ne', (Real.exp_pos 1).ne']
  rw [hratio, Real.log_inv, Real.log_exp]
  ring

/-- Strict monotonicity of the phase derivative `t ↦ log (t / (2 * π * r))` on `(0, +∞)` for
`r > 0`, showing that `t₀ = 2 * π * r` is the unique stationary point. -/
theorem stationaryPhase_deriv_strictMonoOn {r : ℝ} (hr : 0 < r) :
    StrictMonoOn (fun t ↦ Real.log (t / (2 * Real.pi * r))) (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ _ht₂ hlt
  have h2pir_pos : 0 < 2 * Real.pi * r := by positivity
  exact Real.log_lt_log (div_pos ht₁ h2pir_pos) (div_lt_div_of_pos_right hlt h2pir_pos)

/-- Global minimum of `stationaryPhase r` on `(0, +∞)`: for all `r > 0` and `t > 0`,
`Φ_r(2 * π * r) ≤ Φ_r(t)`. -/
theorem stationaryPhase_min_le {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    stationaryPhase r (2 * Real.pi * r) ≤ stationaryPhase r t := by
  have h2pir_pos : 0 < 2 * Real.pi * r := by positivity
  have hlog_le : Real.log (2 * Real.pi * r / t) ≤ 2 * Real.pi * r / t - 1 :=
    Real.log_le_sub_one_of_pos (div_pos h2pir_pos ht)
  have hmul_le : t * Real.log (2 * Real.pi * r / t) ≤ 2 * Real.pi * r - t := by
    have h := mul_le_mul_of_nonneg_left hlog_le ht.le
    rwa [mul_sub, mul_div_cancel₀ _ ht.ne', mul_one] at h
  have hratio : t / (2 * Real.pi * Real.exp 1 * r) = (2 * Real.pi * r / t)⁻¹ / Real.exp 1 := by
    field_simp [ht.ne', h2pir_pos.ne', (Real.exp_pos 1).ne']
  have hlog_eq :
      Real.log (t / (2 * Real.pi * Real.exp 1 * r)) = -Real.log (2 * Real.pi * r / t) - 1 := by
    rw [hratio, Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_inv, Real.log_exp]
  rw [(stationaryPhase_critical_point hr).2, stationaryPhase, hlog_eq]
  linarith

private noncomputable def dampedGammaMellin (r ε : ℝ) (s : ℂ) : ℂ :=
  Complex.exp (-s * Complex.log ((ε : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I)) *
    Complex.Gamma s

private lemma dampedGammaMellin_param_props {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    let w : ℂ := (ε : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I
    let rε : ℝ := ‖w‖ / (2 * Real.pi)
    let α : ℝ := Real.arctan (ε / (2 * Real.pi * r))
    0 < w.re ∧ 0 < w.im ∧ r ≤ rε ∧ 2 * Real.pi * rε = ‖w‖ ∧ ‖w‖ ≤ ε + 2 * Real.pi * r ∧
      0 < α ∧ α < Real.pi / 2 ∧
      Complex.log w = (Real.log ‖w‖ : ℂ) + ((Real.pi / 2 - α : ℝ) : ℂ) * Complex.I := by
  intro w rε α
  have h2pir : 0 < 2 * Real.pi * r := by positivity
  have hre : w.re = ε := by simp [w]
  have him : w.im = 2 * Real.pi * r := by simp [w]
  have hw_ge : 2 * Real.pi * r ≤ ‖w‖ := by
    simpa [him, abs_of_pos h2pir] using Complex.abs_im_le_norm w
  have hrε_ge : r ≤ rε := by
    dsimp [rε]
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hmul : 2 * Real.pi * rε = ‖w‖ := by
    dsimp [rε]; field_simp [Real.pi_ne_zero]
  have hw_le : ‖w‖ ≤ ε + 2 * Real.pi * r := by
    calc ‖w‖ ≤ ‖(ε : ℂ)‖ + ‖((2 * Real.pi * r : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = ε + 2 * Real.pi * r := by
        rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_of_nonneg hε.le, Real.norm_of_nonneg h2pir.le]
  have hα_pos : 0 < α := by
    simpa [α, Real.arctan_zero] using Real.arctan_strictMono (div_pos hε h2pir)
  have hα_lt : α < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have harg : w.arg = Real.pi / 2 - α := by
    rw [Complex.arg_eq_pi_div_two_sub_arctan_of_im_pos (by linarith : 0 < w.im), hre, him]
  have hlog : Complex.log w = (Real.log ‖w‖ : ℂ) + ((Real.pi / 2 - α : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.log_re, Complex.log_im, harg]
  exact ⟨by linarith, by linarith, hrε_ge, hmul, hw_le, hα_pos, hα_lt, hlog⟩

private lemma dampedGammaMellin_eq_factor {r ε σ t : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    let w : ℂ := (ε : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I
    let rε : ℝ := ‖w‖ / (2 * Real.pi)
    let α : ℝ := Real.arctan (ε / (2 * Real.pi * r))
    dampedGammaMellin r ε ((σ : ℂ) + (t : ℂ) * Complex.I) =
      Complex.exp (Complex.I * ((α * σ : ℝ) : ℂ)) * Complex.exp (-((α * t : ℝ) : ℂ)) *
        gammaMellinOsc rε ((σ : ℂ) + (t : ℂ) * Complex.I) := by
  intro w rε α
  obtain ⟨_, _, hrε_ge, hmul, _, _, _, hlog⟩ := dampedGammaMellin_param_props hr hε
  have hrε_pos : 0 < rε := lt_of_lt_of_le hr hrε_ge
  have hw_pos : 0 < ‖w‖ := by rw [← hmul]; positivity
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hlog_i : Complex.log (((2 * Real.pi * rε : ℝ) : ℂ) * Complex.I) =
      (Real.log ‖w‖ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [hmul]
    have hnorm : ‖((‖w‖ : ℝ) : ℂ) * Complex.I‖ = ‖w‖ := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hw_pos.le]
    have harg : (((‖w‖ : ℝ) : ℂ) * Complex.I).arg = Real.pi / 2 :=
      Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp, by simp [hw_pos]⟩
    apply Complex.ext
    · rw [Complex.log_re, hnorm]; simp
    · rw [Complex.log_im, harg]; simp
  rw [dampedGammaMellin, gammaMellinOsc_eq_exp_log_mul_Gamma hrε_pos, hlog, hlog_i]
  have hexp_eq :
      Complex.exp (-s * ((Real.log ‖w‖ : ℂ) + ((Real.pi / 2 - α : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (Complex.I * ((α * σ : ℝ) : ℂ)) * Complex.exp (-((α * t : ℝ) : ℂ)) *
          Complex.exp (-s * ((Real.log ‖w‖ : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp only [s]
    push_cast
    linear_combination (α * t : ℂ) * Complex.I_sq
  rw [hexp_eq]
  ring

private lemma norm_dampedGammaMellin_exp_le {r ε σ t : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hσ : 0 ≤ σ) :
    let w : ℂ := (ε : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I
    let α : ℝ := Real.arctan (ε / (2 * Real.pi * r))
    ‖Complex.exp (-((σ : ℂ) + (t : ℂ) * Complex.I) * Complex.log w)‖ ≤
      r ^ (-σ) * Real.exp ((Real.pi / 2 - α) * t) := by
  intro w α
  obtain ⟨_, _, hrε_ge, hmul, _, _, _, hlog⟩ := dampedGammaMellin_param_props hr hε
  have hrε_pos : 0 < ‖w‖ / (2 * Real.pi) := lt_of_lt_of_le hr hrε_ge
  have hw_pos : 0 < ‖w‖ := by rw [← hmul]; positivity
  rw [Complex.norm_exp, hlog]
  have hre : (-((σ : ℂ) + (t : ℂ) * Complex.I) *
      ((Real.log ‖w‖ : ℂ) + ((Real.pi / 2 - α : ℝ) : ℂ) * Complex.I)).re =
      -σ * Real.log ‖w‖ + (Real.pi / 2 - α) * t := by
    simp [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im]
    ring
  have hpow_eq : Real.exp (-σ * Real.log ‖w‖) = ‖w‖ ^ (-σ) := by
    rw [Real.rpow_def_of_pos hw_pos, mul_comm]
  rw [hre, Real.exp_add, hpow_eq]
  have hr_le : r ≤ ‖w‖ := by
    calc r ≤ 2 * Real.pi * r := by nlinarith [Real.pi_gt_three]
      _ ≤ 2 * Real.pi * (‖w‖ / (2 * Real.pi)) := mul_le_mul_of_nonneg_left hrε_ge (by positivity)
      _ = ‖w‖ := hmul
  have hpow_le : ‖w‖ ^ (-σ) ≤ r ^ (-σ) := by
    rw [Real.rpow_neg hw_pos.le, Real.rpow_neg hr.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hr σ) (Real.rpow_le_rpow hr.le hr_le hσ)
  exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)

private lemma integrable_dampedGammaMellin_vertical {r ε σ : ℝ} (_hr : 0 < r) (hε : 0 < ε)
    (hσ : σ ∈ Set.Icc (1 / 4 : ℝ) 2) :
    Integrable (fun t : ℝ ↦ dampedGammaMellin r ε ((σ : ℂ) + (t : ℂ) * Complex.I)) := by
  set w : ℂ := (ε : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I
  have hw_re : 0 < w.re := by simp [w, hε]
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hσ_pos : 0 < σ := by linarith [hσ.1]
  have hint := (Asymptotics.integral_Gamma_mul_cpow_neg hσ_pos hw_re).1
  refine hint.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [Complex.cpow_def_of_ne_zero hw_ne, mul_comm (Complex.log w), mul_comm (Complex.Gamma _)]
  rfl

private lemma tendsto_dampedGammaMellin_im_atTop {r ε κ : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hκ : κ ∈ Set.Icc (1 / 4 : ℝ) 2) :
    Tendsto (dampedGammaMellin r ε)
      (comap Complex.im atTop ⊓ 𝓟 ([[(1 / 4 : ℝ), κ]] ×ℂ Set.univ)) (𝓝 0) := by
  obtain ⟨_, _, hrε_ge, _, _, hα_pos, _, _⟩ := dampedGammaMellin_param_props hr hε
  set w : ℂ := (ε : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I
  set rε : ℝ := ‖w‖ / (2 * Real.pi)
  set α : ℝ := Real.arctan (ε / (2 * Real.pi * r))
  have hrε_pos : 0 < rε := lt_of_lt_of_le hr hrε_ge
  set C : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 3 *
    max (rε ^ (-(1 / 4 : ℝ))) (rε ^ (-(2 : ℝ))) * (6 / α ^ 3)
  have hlim : Tendsto (fun z : ℂ ↦ C / z.im)
      (comap Complex.im atTop ⊓ 𝓟 ([[(1 / 4 : ℝ), κ]] ×ℂ Set.univ)) (𝓝 0) := by
    have him : Tendsto Complex.im
        (comap Complex.im atTop ⊓ 𝓟 ([[(1 / 4 : ℝ), κ]] ×ℂ Set.univ)) atTop :=
      tendsto_comap.mono_left inf_le_left
    exact tendsto_const_nhds.div_atTop him
  refine squeeze_zero_norm' ?_ hlim
  have hev1 : ∀ᶠ z : ℂ in comap Complex.im atTop ⊓ 𝓟 ([[(1 / 4 : ℝ), κ]] ×ℂ Set.univ),
      4 ≤ z.im :=
    Filter.Eventually.filter_mono inf_le_left
      (eventually_comap.mpr ((eventually_ge_atTop (4 : ℝ)).mono fun _ hb _ ha ↦ ha ▸ hb))
  have hev2 : ∀ᶠ z : ℂ in comap Complex.im atTop ⊓ 𝓟 ([[(1 / 4 : ℝ), κ]] ×ℂ Set.univ),
      z ∈ [[(1 / 4 : ℝ), κ]] ×ℂ Set.univ :=
    Filter.Eventually.filter_mono inf_le_right (mem_principal_self _)
  filter_upwards [hev1, hev2] with z hzim hzstrip
  have hzre_u : z.re ∈ [[(1 / 4 : ℝ), κ]] := (Complex.mem_reProdIm.mp hzstrip).1
  rw [Set.uIcc_of_le hκ.1] at hzre_u
  have hzre : z.re ∈ Set.Icc (1 / 4 : ℝ) 2 := ⟨hzre_u.1, hzre_u.2.trans hκ.2⟩
  have hz_eq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  conv_lhs => rw [hz_eq, dampedGammaMellin_eq_factor hr hε]
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  simp only [mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im, Complex.ofReal_im,
    mul_zero, sub_self, Real.exp_zero, one_mul, neg_re]
  have hosc := norm_gammaMellinOsc_le hrε_pos hzre hzim
  have hr_bd : rε ^ (-z.re) ≤ max (rε ^ (-(1 / 4 : ℝ))) (rε ^ (-(2 : ℝ))) := by
    by_cases h1 : 1 ≤ rε
    · exact (Real.rpow_le_rpow_of_exponent_le h1 (by linarith [hzre.1])).trans (le_max_left _ _)
    · push Not at h1
      exact (Real.rpow_le_rpow_of_exponent_ge hrε_pos h1.le (by linarith [hzre.2])).trans
        (le_max_right _ _)
  have ht_bd : z.im ^ (z.re - 1 / 2) ≤ z.im ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hzre.2])
  have hexp_bd : Real.exp (-(α * z.im)) * z.im ^ (2 : ℝ) ≤ (6 / α ^ 3) / z.im := by
    have hsum := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ α * z.im) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    have hfac3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num
    rw [hfac3] at hsum
    have hcub : (α * z.im) ^ 3 / 6 ≤ Real.exp (α * z.im) := by
      have h0 : 0 ≤ α * z.im := by positivity
      nlinarith [sq_nonneg (α * z.im)]
    have hz_pos : 0 < z.im := by linarith
    have hpow2 : z.im ^ (2 : ℝ) = z.im ^ 2 := by simp
    rw [hpow2, Real.exp_neg, ← div_eq_inv_mul, div_le_div_iff₀ (Real.exp_pos _) hz_pos]
    calc z.im ^ 2 * z.im = (6 / α ^ 3) * ((α * z.im) ^ 3 / 6) := by
          field_simp [hα_pos.ne']
      _ ≤ (6 / α ^ 3) * Real.exp (α * z.im) :=
          mul_le_mul_of_nonneg_left hcub (by positivity)
  calc Real.exp (-(α * z.im)) * ‖gammaMellinOsc rε ((z.re : ℂ) + (z.im : ℂ) * Complex.I)‖
    _ ≤ Real.exp (-(α * z.im)) *
          (Real.sqrt (2 * Real.pi) * Real.exp 3 * rε ^ (-z.re) * z.im ^ (z.re - 1 / 2)) :=
        mul_le_mul_of_nonneg_left hosc (Real.exp_nonneg _)
    _ ≤ Real.exp (-(α * z.im)) *
          (Real.sqrt (2 * Real.pi) * Real.exp 3 *
            max (rε ^ (-(1 / 4 : ℝ))) (rε ^ (-(2 : ℝ))) * z.im ^ (2 : ℝ)) := by
        gcongr
    _ = Real.sqrt (2 * Real.pi) * Real.exp 3 *
          max (rε ^ (-(1 / 4 : ℝ))) (rε ^ (-(2 : ℝ))) *
          (Real.exp (-(α * z.im)) * z.im ^ (2 : ℝ)) := by ring
    _ ≤ Real.sqrt (2 * Real.pi) * Real.exp 3 *
          max (rε ^ (-(1 / 4 : ℝ))) (rε ^ (-(2 : ℝ))) * ((6 / α ^ 3) / z.im) :=
        mul_le_mul_of_nonneg_left hexp_bd (by positivity)
    _ = C / z.im := by dsimp [C]; ring

private lemma cauchy_shift_dampedGammaMellin {r ε κ T : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hκ : κ ∈ Set.Icc (1 / 2 : ℝ) 2) :
    ∫ t in Set.Ioi T, dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I) =
      (∫ t in Set.Ioi T, dampedGammaMellin r ε ((1 / 4 : ℝ) + (t : ℂ) * Complex.I)) +
        Complex.I * ∫ x in (1 / 4 : ℝ)..κ,
          dampedGammaMellin r ε ((x : ℂ) + (T : ℂ) * Complex.I) := by
  have hdiff_half : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ (dampedGammaMellin r ε) z := by
    intro z hz
    have hgam : DifferentiableAt ℂ Complex.Gamma z := by
      refine Complex.differentiableAt_Gamma z fun m hm ↦ ?_
      have hre := congrArg Complex.re hm
      simp only [neg_re, natCast_re] at hre
      have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hexp : DifferentiableAt ℂ (fun s : ℂ ↦
        Complex.exp (-s * Complex.log ((ε : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I))) z := by
      fun_prop
    exact hexp.mul hgam
  have hcont : ContinuousOn (dampedGammaMellin r ε) ([[(1 / 4 : ℝ), κ]] ×ℂ Set.Ici T) := by
    intro z hz
    have hzre := (Complex.mem_reProdIm.mp hz).1
    rw [Set.uIcc_of_le (by linarith [hκ.1])] at hzre
    exact (hdiff_half z (by linarith [hzre.1])).continuousAt.continuousWithinAt
  have hdiff : ∀ z ∈ ((Set.Ioo (min (1 / 4 : ℝ) κ) (max (1 / 4 : ℝ) κ)) ×ℂ Set.Ioi T) \ ∅,
      DifferentiableAt ℂ (dampedGammaMellin r ε) z := by
    intro z hz
    have hzre := (Complex.mem_reProdIm.mp hz.1).1
    rw [min_eq_left (by linarith [hκ.1])] at hzre
    exact hdiff_half z (by linarith [hzre.1])
  have hint1 : IntegrableOn
      (fun t : ℝ ↦ dampedGammaMellin r ε (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
      (Set.Ioi T) volume :=
    (integrable_dampedGammaMellin_vertical hr hε ⟨le_rfl, by norm_num⟩).integrableOn
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I))
      (Set.Ioi T) volume :=
    (integrable_dampedGammaMellin_vertical hr hε ⟨by linarith [hκ.1], hκ.2⟩).integrableOn
  have htend := tendsto_dampedGammaMellin_im_atTop hr hε ⟨by linarith [hκ.1], hκ.2⟩
  have hzero :=
    integral_boundary_unbounded_rect_eq_zero_of_differentiable_on_off_countable_of_integrable_on
      T hcont ∅ Set.countable_empty hdiff hint1 hint2 htend
  simp only [smul_eq_mul] at hzero
  apply mul_left_cancel₀ Complex.I_ne_zero
  calc Complex.I * (∫ t in Set.Ioi T, dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I))
    _ = Complex.I * (∫ t in Set.Ioi T,
          dampedGammaMellin r ε (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
        (∫ x in (1 / 4 : ℝ)..κ, dampedGammaMellin r ε ((x : ℂ) + (T : ℂ) * Complex.I)) := by
          linear_combination hzero
    _ = Complex.I * ((∫ t in Set.Ioi T,
          dampedGammaMellin r ε (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) +
          Complex.I * (∫ x in (1 / 4 : ℝ)..κ,
            dampedGammaMellin r ε ((x : ℂ) + (T : ℂ) * Complex.I))) := by
          rw [mul_add, ← mul_assoc, Complex.I_mul_I]
          ring

private lemma norm_integral_dampedGammaMellin_Iic_four_le {C₀ r ε κ : ℝ}
    (hC₀ : ∀ σ ∈ Set.Icc (1 / 4 : ℝ) 2, Real.Gamma σ ≤ C₀ ∧ Real.Gamma (σ + 2) ≤ C₀)
    (hr : 0 < r) (hε : 0 < ε) (hκ : κ ∈ Set.Icc (1 / 2 : ℝ) 2) :
    ‖∫ t in Set.Iic (4 : ℝ), dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      (16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ * r ^ (-κ) := by
  obtain ⟨_, _, _, _, _, hα_pos, hα_lt, _⟩ := dampedGammaMellin_param_props hr hε
  set α : ℝ := Real.arctan (ε / (2 * Real.pi * r))
  have hκ' : κ ∈ Set.Icc (1 / 4 : ℝ) 2 := ⟨by linarith [hκ.1], hκ.2⟩
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (Real.Gamma_pos_of_pos (by linarith [hκ.1])) (hC₀ κ hκ').1
  have hint : Integrable (fun t : ℝ ↦ dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)) :=
    integrable_dampedGammaMellin_vertical hr hε hκ'
  rw [← Set.Iic_union_Ioc_eq_Iic (by norm_num : (0 : ℝ) ≤ 4),
    MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint.integrableOn hint.integrableOn]
  have h1 : ‖∫ t in Set.Iic (0 : ℝ), dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      16 * Real.pi * C₀ * r ^ (-κ) := by
    have hpt : ∀ t ∈ Set.Iic (0 : ℝ),
        ‖dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          (16 * C₀ * r ^ (-κ)) * (1 + t ^ 2)⁻¹ := by
      intro t ht
      have hexp := norm_dampedGammaMellin_exp_le hr hε (by linarith [hκ.1] : 0 ≤ κ) (t := t)
      have hexp1 : Real.exp ((Real.pi / 2 - α) * t) ≤ 1 := by
        rw [Real.exp_le_one_iff]; exact mul_nonpos_of_nonneg_of_nonpos (by linarith) ht
      have hgam := norm_Gamma_vertical_le_inv_one_add_sq hC₀ hκ' (t := t)
      calc ‖dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖
        _ = ‖Complex.exp (-((κ : ℂ) + (t : ℂ) * Complex.I) *
              Complex.log ((ε : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I))‖ *
            ‖Complex.Gamma ((κ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_mul _ _
        _ ≤ (r ^ (-κ) * 1) * (16 * C₀ / (1 + t ^ 2)) :=
            mul_le_mul (hexp.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
              hgam (norm_nonneg _) (by positivity)
        _ = (16 * C₀ * r ^ (-κ)) * (1 + t ^ 2)⁻¹ := by ring
    calc ‖∫ t in Set.Iic (0 : ℝ), dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖
      _ ≤ ∫ t in Set.Iic (0 : ℝ), ‖dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Iic (0 : ℝ), (16 * C₀ * r ^ (-κ)) * (1 + t ^ 2)⁻¹ :=
          MeasureTheory.setIntegral_mono_on hint.norm.integrableOn
            (integrable_inv_one_add_sq.const_mul _).integrableOn measurableSet_Iic hpt
      _ ≤ ∫ t : ℝ, (16 * C₀ * r ^ (-κ)) * (1 + t ^ 2)⁻¹ :=
          MeasureTheory.setIntegral_le_integral (integrable_inv_one_add_sq.const_mul _)
            (Filter.Eventually.of_forall fun t ↦ by positivity)
      _ = 16 * Real.pi * C₀ * r ^ (-κ) := by
          rw [MeasureTheory.integral_const_mul, integral_univ_inv_one_add_sq]; ring
  have h2 : ‖∫ t in Set.Ioc (0 : ℝ) 4, dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      64 * Real.exp (2 * Real.pi) * C₀ * r ^ (-κ) := by
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 4)]
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) 4,
        ‖dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          16 * Real.exp (2 * Real.pi) * C₀ * r ^ (-κ) := by
      intro t ht
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 4)] at ht
      have hexp := norm_dampedGammaMellin_exp_le hr hε (by linarith [hκ.1] : 0 ≤ κ) (t := t)
      have hexp1 : Real.exp ((Real.pi / 2 - α) * t) ≤ Real.exp (2 * Real.pi) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1, ht.2, hα_pos, Real.pi_pos])
      have hgam := (norm_Gamma_vertical_le_inv_one_add_sq hC₀ hκ' (t := t)).trans
        (div_le_self (by positivity) (by nlinarith [sq_nonneg t]))
      calc ‖dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖
        _ = ‖Complex.exp (-((κ : ℂ) + (t : ℂ) * Complex.I) *
              Complex.log ((ε : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I))‖ *
            ‖Complex.Gamma ((κ : ℂ) + (t : ℂ) * Complex.I)‖ := norm_mul _ _
        _ ≤ (r ^ (-κ) * Real.exp (2 * Real.pi)) * (16 * C₀) :=
            mul_le_mul (hexp.trans (mul_le_mul_of_nonneg_left hexp1 (by positivity)))
              hgam (norm_nonneg _) (by positivity)
        _ = 16 * Real.exp (2 * Real.pi) * C₀ * r ^ (-κ) := by ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq ?_
    norm_num; ring
  calc ‖(∫ t in Set.Iic (0 : ℝ), dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)) +
          (∫ t in Set.Ioc (0 : ℝ) 4, dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I))‖
    _ ≤ ‖∫ t in Set.Iic (0 : ℝ), dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖ +
        ‖∫ t in Set.Ioc (0 : ℝ) 4, dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖ :=
        norm_add_le _ _
    _ ≤ 16 * Real.pi * C₀ * r ^ (-κ) + 64 * Real.exp (2 * Real.pi) * C₀ * r ^ (-κ) :=
        add_le_add h1 h2
    _ = (16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ * r ^ (-κ) := by ring

private lemma norm_integral_dampedGammaMellin_Ioi_T_le {r ε κ T : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hε_le : ε ≤ (T - 2 * Real.pi * r) / 2) (hκ : κ ∈ Set.Icc (1 / 2 : ℝ) 2) (hT : 4 ≤ T)
    (ht₀_lt : 2 * Real.pi * r < T) :
    ‖∫ t in Set.Ioi T, dampedGammaMellin r ε ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      44 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ + 1 / 2) /
          (T - 2 * Real.pi * r) +
        2 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ - 1 / 2) := by
  obtain ⟨_, _, hrε_ge, hmul, hw_le, hα_pos, _, _⟩ := dampedGammaMellin_param_props hr hε
  set w : ℂ := (ε : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I
  set rε : ℝ := ‖w‖ / (2 * Real.pi)
  set α : ℝ := Real.arctan (ε / (2 * Real.pi * r))
  have hrε_pos : 0 < rε := lt_of_lt_of_le hr hrε_ge
  have hT_pos : 0 < T := by linarith
  have hr_lt_T : r < T := by nlinarith [Real.pi_gt_three]
  rw [cauchy_shift_dampedGammaMellin hr hε hκ]
  have hhoriz : ‖Complex.I * ∫ x in (1 / 4 : ℝ)..κ,
      dampedGammaMellin r ε ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤
      2 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ - 1 / 2) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    have hpt : ∀ x ∈ Set.uIoc (1 / 4 : ℝ) κ,
        ‖dampedGammaMellin r ε ((x : ℂ) + (T : ℂ) * Complex.I)‖ ≤
          Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ - 1 / 2) := by
      intro x hx
      rw [Set.uIoc_of_le (by linarith [hκ.1])] at hx
      have hx_mem : x ∈ Set.Icc (1 / 4 : ℝ) 2 := ⟨hx.1.le, hx.2.trans hκ.2⟩
      rw [dampedGammaMellin_eq_factor hr hε, norm_mul, norm_mul, Complex.norm_exp,
        Complex.norm_exp]
      simp only [mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero, one_mul, neg_re]
      have hexp1 : Real.exp (-(α * T)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith
      have hosc := norm_gammaMellinOsc_le hrε_pos hx_mem hT
      have hrε_pow : rε ^ (-x) ≤ r ^ (-x) := by
        rw [Real.rpow_neg hrε_pos.le, Real.rpow_neg hr.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hr x)
          (Real.rpow_le_rpow hr.le hrε_ge (by linarith [hx.1]))
      have hmono : r ^ (-x) * T ^ (x - 1 / 2) ≤ r ^ (-κ) * T ^ (κ - 1 / 2) := by
        have hrew : ∀ u : ℝ, r ^ (-u) * T ^ (u - 1 / 2) = (T / r) ^ u * T ^ (-(1 / 2 : ℝ)) := by
          intro u
          rw [Real.div_rpow hT_pos.le hr.le, div_eq_mul_inv (T ^ u), ← Real.rpow_neg hr.le,
            mul_comm (T ^ u), mul_assoc, ← Real.rpow_add hT_pos, sub_eq_add_neg]
        rw [hrew x, hrew κ]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le ((one_le_div hr).mpr hr_lt_T.le) hx.2) (by positivity)
      calc Real.exp (-(α * T)) * ‖gammaMellinOsc rε ((x : ℂ) + (T : ℂ) * Complex.I)‖
        _ ≤ 1 * (Real.sqrt (2 * Real.pi) * Real.exp 3 * rε ^ (-x) * T ^ (x - 1 / 2)) :=
            mul_le_mul hexp1 hosc (norm_nonneg _) zero_le_one
        _ = Real.sqrt (2 * Real.pi) * Real.exp 3 * (rε ^ (-x) * T ^ (x - 1 / 2)) := by ring
        _ ≤ Real.sqrt (2 * Real.pi) * Real.exp 3 * (r ^ (-x) * T ^ (x - 1 / 2)) := by gcongr
        _ ≤ Real.sqrt (2 * Real.pi) * Real.exp 3 * (r ^ (-κ) * T ^ (κ - 1 / 2)) := by gcongr
        _ = Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ - 1 / 2) := by ring
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |κ - 1 / 4| ≤ 2 := by
      rw [abs_of_nonneg (by linarith [hκ.1])]; linarith [hκ.2]
    calc ‖∫ x in (1 / 4 : ℝ)..κ, dampedGammaMellin r ε ((x : ℂ) + (T : ℂ) * Complex.I)‖
      _ ≤ Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ - 1 / 2) * |κ - 1 / 4| := hbd
      _ ≤ Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ - 1 / 2) * 2 :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = 2 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ - 1 / 2) := by ring
  have hvert : ‖∫ t in Set.Ioi T, dampedGammaMellin r ε ((1 / 4 : ℝ) + (t : ℂ) * Complex.I)‖ ≤
      44 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ + 1 / 2) /
        (T - 2 * Real.pi * r) := by
    have hint1 : IntegrableOn
        (fun t : ℝ ↦ dampedGammaMellin r ε (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I))
        (Set.Ioi T) volume :=
      (integrable_dampedGammaMellin_vertical hr hε ⟨le_rfl, by norm_num⟩).integrableOn
    have hlim := (MeasureTheory.intervalIntegral_tendsto_integral_Ioi T hint1
      (b := fun R : ℝ ↦ R) tendsto_id).norm
    refine le_of_tendsto hlim ((eventually_ge_atTop T).mono fun R hR ↦ ?_)
    have hpull :
        ∫ t in T..R, dampedGammaMellin r ε (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((α * (1 / 4) : ℝ) : ℂ)) *
            ∫ t in T..R, Complex.exp (-((α * t : ℝ) : ℂ)) *
              gammaMellinOsc rε (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [dampedGammaMellin_eq_factor hr hε, mul_assoc]
    rw [hpull, norm_mul, Complex.norm_exp]
    simp only [mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero, one_mul]
    set δ : ℝ := (T - 2 * Real.pi * r) / (2 * T)
    have hδ_pos : 0 < δ := by dsimp [δ]; positivity
    have hφ : ∀ t ∈ Set.Icc T R, δ ≤ |Real.log (t / (2 * Real.pi * rε))| := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h2pirε_le : 2 * Real.pi * rε ≤ (T + 2 * Real.pi * r) / 2 := by rw [hmul]; linarith
      have hratio_le : 2 * Real.pi * rε / t ≤ 1 - δ := by
        have h1 : 2 * Real.pi * rε / t ≤ ((T + 2 * Real.pi * r) / 2) / T :=
          (div_le_div_of_nonneg_right h2pirε_le ht_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) hT_pos ht.1)
        have h2 : ((T + 2 * Real.pi * r) / 2) / T = 1 - δ := by
          dsimp [δ]; field_simp [hT_pos.ne']; ring
        linarith
      have hlog_neg : Real.log (2 * Real.pi * rε / t) ≤ -δ := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2 * Real.pi * rε / t)]
      have hinv : t / (2 * Real.pi * rε) = (2 * Real.pi * rε / t)⁻¹ := by
        field_simp [ht_pos.ne', Real.pi_ne_zero, hrε_pos.ne']
      exact (by rw [hinv, Real.log_inv]; linarith : δ ≤ Real.log (t / (2 * Real.pi * rε))).trans
        (le_abs_self _)
    have hbd := norm_integral_damped_gammaMellinOsc_quarter_le hrε_pos hα_pos.le hT hR hδ_pos hφ
    have hpow_le : rε ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 4 : ℝ)) * (2 * T) ≤
        2 * r ^ (-κ) * T ^ (κ + 1 / 2) := by
      have hrε_le : rε ^ (-(1 / 4 : ℝ)) ≤ r ^ (-(1 / 4 : ℝ)) := by
        rw [Real.rpow_neg hrε_pos.le, Real.rpow_neg hr.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hr _)
          (Real.rpow_le_rpow hr.le hrε_ge (by norm_num))
      have hratio_pow : (r / T) ^ (κ - 1 / 4) ≤ 1 :=
        Real.rpow_le_one (by positivity) (div_le_one_of_le₀ hr_lt_T.le hT_pos.le)
          (by linarith [hκ.1])
      have hid : r ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 4 : ℝ)) * T =
          r ^ (-κ) * T ^ (κ + 1 / 2) * (r / T) ^ (κ - 1 / 4) := by
        rw [Real.div_rpow hr.le hT_pos.le, div_eq_mul_inv (r ^ (κ - 1 / 4)),
          ← Real.rpow_neg hT_pos.le]
        have hr_comb : r ^ (-κ) * r ^ (κ - 1 / 4) = r ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hr]; congr 1; ring
        have hT_comb : T ^ (κ + 1 / 2) * T ^ (-(κ - 1 / 4)) = T ^ (-(1 / 4 : ℝ)) * T := by
          rw [← Real.rpow_add hT_pos, ← Real.rpow_add_one hT_pos.ne']; congr 1; ring
        calc r ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 4 : ℝ)) * T
          _ = r ^ (-(1 / 4 : ℝ)) * (T ^ (-(1 / 4 : ℝ)) * T) := by ring
          _ = (r ^ (-κ) * r ^ (κ - 1 / 4)) * (T ^ (κ + 1 / 2) * T ^ (-(κ - 1 / 4))) := by
              rw [hr_comb, hT_comb]
          _ = r ^ (-κ) * T ^ (κ + 1 / 2) * (r ^ (κ - 1 / 4) * T ^ (-(κ - 1 / 4))) := by ring
      calc rε ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 4 : ℝ)) * (2 * T)
        _ ≤ r ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 4 : ℝ)) * (2 * T) := by gcongr
        _ = 2 * (r ^ (-κ) * T ^ (κ + 1 / 2) * (r / T) ^ (κ - 1 / 4)) := by rw [← hid]; ring
        _ ≤ 2 * (r ^ (-κ) * T ^ (κ + 1 / 2) * 1) := by gcongr
        _ = 2 * r ^ (-κ) * T ^ (κ + 1 / 2) := by ring
    calc ‖∫ t in T..R, Complex.exp (-((α * t : ℝ) : ℂ)) *
            gammaMellinOsc rε (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖
      _ ≤ 22 * Real.sqrt (2 * Real.pi) * Real.exp 3 * rε ^ (-(1 / 4 : ℝ)) *
            T ^ (-(1 / 4 : ℝ)) / δ := hbd
      _ = 22 * Real.sqrt (2 * Real.pi) * Real.exp 3 *
            (rε ^ (-(1 / 4 : ℝ)) * T ^ (-(1 / 4 : ℝ)) * (2 * T)) /
            (T - 2 * Real.pi * r) := by
          dsimp [δ]; field_simp [hT_pos.ne', (sub_pos.mpr ht₀_lt).ne']
      _ ≤ 22 * Real.sqrt (2 * Real.pi) * Real.exp 3 *
            (2 * r ^ (-κ) * T ^ (κ + 1 / 2)) / (T - 2 * Real.pi * r) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by linarith)
      _ = 44 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ + 1 / 2) /
            (T - 2 * Real.pi * r) := by ring
  exact (norm_add_le _ _).trans (add_le_add hvert hhoriz)

private lemma norm_integral_gammaMellinOsc_sub_exp_case_D {C₀ r κ T : ℝ}
    (hC₀ : ∀ σ ∈ Set.Icc (1 / 4 : ℝ) 2, Real.Gamma σ ≤ C₀ ∧ Real.Gamma (σ + 2) ≤ C₀)
    (hr : 0 < r) (hκ : κ ∈ Set.Icc (1 / 2 : ℝ) 2) (h8 : 8 < 2 * Real.pi * r)
    (hgap : 2 * Real.pi * r < T - 2 * Real.sqrt T) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (4 : ℝ)..T, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)) -
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))‖ ≤
      ((16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ +
          90 * Real.sqrt (2 * Real.pi) * Real.exp 3) *
        r ^ (-κ) *
        (T ^ (κ - 1 / 2) + T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by
  have hκ' : κ ∈ Set.Icc (1 / 4 : ℝ) 2 := ⟨by linarith [hκ.1], hκ.2⟩
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (Real.Gamma_pos_of_pos (by linarith [hκ.1])) (hC₀ κ hκ').1
  have ht₀_lt : 2 * Real.pi * r < T := by linarith [Real.sqrt_nonneg T]
  have hT : 4 ≤ T := by linarith
  have h1_le_Tpow : 1 ≤ T ^ (κ - 1 / 2) :=
    Real.one_le_rpow (by linarith) (by linarith [hκ.1])
  set ε₀ : ℝ := min 1 ((T - 2 * Real.pi * r) / 2)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by linarith)
  let ε : ℕ → ℝ := fun n ↦ ε₀ / (n + 1 : ℝ)
  let w : ℕ → ℂ := fun n ↦ (ε n : ℂ) + ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I
  let f : ℕ → ℝ → ℂ := fun n t ↦ dampedGammaMellin r (ε n) ((κ : ℂ) + (t : ℂ) * Complex.I)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ div_pos hε₀_pos (by positivity)
  have hε_le : ∀ n, ε n ≤ (T - 2 * Real.pi * r) / 2 := fun n ↦
    (div_le_self hε₀_pos.le (by norm_cast; omega)).trans (min_le_right _ _)
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hw_tend : Tendsto w atTop (𝓝 (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I)) := by
    simpa [w] using (Complex.continuous_ofReal.tendsto 0 |>.comp hε_tend).add
      (tendsto_const_nhds (x := ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I))
  have hexp_tend : Tendsto (fun n ↦ Complex.exp (-w n)) atTop
      (𝓝 (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)))) := by
    have hcexp : Complex.exp (-(((2 * Real.pi * r : ℝ) : ℂ) * Complex.I)) =
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) := by
      congr 1; push_cast; ring
    rw [← hcexp]; exact (Complex.continuous_exp.tendsto _).comp hw_tend.neg
  have hint_tend : Tendsto (fun n ↦ ∫ t in (4 : ℝ)..T, f n t) atTop
      (𝓝 (∫ t in (4 : ℝ)..T, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I))) := by
    simp_rw [intervalIntegral.integral_of_le hT]
    set B : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ - 1 / 2)
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦
        (integrable_dampedGammaMellin_vertical hr (hε_pos n) hκ').aestronglyMeasurable.restrict)
      (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_ ?_
    · intro n
      refine (MeasureTheory.ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ ?_
      obtain ⟨_, _, hrε_ge, _, _, hα_pos, _, _⟩ := dampedGammaMellin_param_props hr (hε_pos n)
      set rε : ℝ := ‖w n‖ / (2 * Real.pi)
      set α : ℝ := Real.arctan (ε n / (2 * Real.pi * r))
      have hrε_pos : 0 < rε := lt_of_lt_of_le hr hrε_ge
      dsimp only [f]
      rw [dampedGammaMellin_eq_factor hr (hε_pos n), norm_mul, norm_mul, Complex.norm_exp,
        Complex.norm_exp]
      simp only [mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
        Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero, one_mul, neg_re]
      have hexp1 : Real.exp (-(α * t)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; nlinarith [ht.1]
      have hosc := norm_gammaMellinOsc_le hrε_pos hκ' ht.1.le
      have hrε_pow : rε ^ (-κ) ≤ r ^ (-κ) := by
        rw [Real.rpow_neg hrε_pos.le, Real.rpow_neg hr.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hr κ)
          (Real.rpow_le_rpow hr.le hrε_ge (by linarith [hκ.1]))
      have ht_pow : t ^ (κ - 1 / 2) ≤ T ^ (κ - 1 / 2) :=
        Real.rpow_le_rpow (by linarith [ht.1]) ht.2 (by linarith [hκ.1])
      calc Real.exp (-(α * t)) * ‖gammaMellinOsc rε ((κ : ℂ) + (t : ℂ) * Complex.I)‖
        _ ≤ 1 * (Real.sqrt (2 * Real.pi) * Real.exp 3 * rε ^ (-κ) * t ^ (κ - 1 / 2)) :=
            mul_le_mul hexp1 hosc (norm_nonneg _) zero_le_one
        _ ≤ B := by
            rw [one_mul]
            exact mul_le_mul (mul_le_mul_of_nonneg_left hrε_pow (by positivity))
              ht_pow (Real.rpow_nonneg (by linarith [ht.1]) _) (by positivity)
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      have hslit : ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I ∈ Complex.slitPlane :=
        Or.inr (by
          rw [mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, mul_one, add_zero]
          positivity)
      have hlog_tend : Tendsto (fun n ↦ Complex.log (w n)) atTop
          (𝓝 (Complex.log (((2 * Real.pi * r : ℝ) : ℂ) * Complex.I))) :=
        (continuousAt_clog hslit).tendsto.comp hw_tend
      rw [gammaMellinOsc_eq_exp_log_mul_Gamma hr]
      exact ((Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hlog_tend)).mul
        tendsto_const_nhds
  have hdiff_tend : Tendsto
      (fun n ↦ ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (4 : ℝ)..T, f n t) - Complex.exp (-w n)‖)
      atTop
      (𝓝 ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          (∫ t in (4 : ℝ)..T, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)) -
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))‖) :=
    ((tendsto_const_nhds.mul hint_tend).sub hexp_tend).norm
  refine le_of_tendsto hdiff_tend (Filter.Eventually.of_forall fun n ↦ ?_)
  have hcm : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, f n t) = Complex.exp (-w n) := by
    have hw_re : 0 < (w n).re := by simp [w, hε_pos n]
    have hw_ne : w n ≠ 0 := fun h ↦ by simp [h] at hw_re
    have hκ_pos : 0 < κ := by linarith [hκ.1]
    have hint := (Asymptotics.integral_Gamma_mul_cpow_neg hκ_pos hw_re).2
    have hfun : (fun t : ℝ ↦ f n t) =
        fun t : ℝ ↦ Complex.Gamma ((κ : ℂ) + (t : ℂ) * Complex.I) *
          (w n) ^ (-((κ : ℂ) + (t : ℂ) * Complex.I)) := by
      funext t
      rw [Complex.cpow_def_of_ne_zero hw_ne, mul_comm (Complex.log (w n)),
        mul_comm (Complex.Gamma _)]
      rfl
    rw [hfun, hint]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ h2pi, one_mul]
  have hint_all := integrable_dampedGammaMellin_vertical hr (hε_pos n) hκ'
  have hsplit : (∫ t : ℝ, f n t) =
      (∫ t in Set.Iic (4 : ℝ), f n t) + (∫ t in (4 : ℝ)..T, f n t) + (∫ t in Set.Ioi T, f n t) := by
    rw [← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (4 : ℝ)),
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn,
      ← Set.Ioc_union_Ioi_eq_Ioi hT,
      MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn,
      intervalIntegral.integral_of_le hT, add_assoc]
  have hsub_eq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (4 : ℝ)..T, f n t) - Complex.exp (-w n) =
      -((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ((∫ t in Set.Iic (4 : ℝ), f n t) + (∫ t in Set.Ioi T, f n t)) := by
    rw [← hcm, hsplit]; ring
  rw [hsub_eq, norm_mul, norm_neg, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; linarith [Real.pi_gt_three]
  have hlow := norm_integral_dampedGammaMellin_Iic_four_le hC₀ hr (hε_pos n) hκ
  have hhigh := norm_integral_dampedGammaMellin_Ioi_T_le hr (hε_pos n) (hε_le n) hκ hT ht₀_lt
  have hgap_inv : 1 / (T - 2 * Real.pi * r) ≤ 2 / (|T - 2 * Real.pi * r| + Real.sqrt T) := by
    rw [abs_of_pos (sub_pos.mpr ht₀_lt), div_le_div_iff₀ (by linarith) (by positivity)]; linarith
  have hhigh' :
      44 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ + 1 / 2) /
          (T - 2 * Real.pi * r) ≤
        88 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) *
          (T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by
    have hmul := mul_le_mul_of_nonneg_left hgap_inv
      (by positivity : 0 ≤ 44 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ + 1 / 2))
    convert hmul using 1 <;> ring
  have hlow' : (16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ * r ^ (-κ) ≤
      (16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ * r ^ (-κ) * T ^ (κ - 1 / 2) :=
    le_mul_of_one_le_right (by positivity) h1_le_Tpow
  calc (2 * Real.pi)⁻¹ * ‖(∫ t in Set.Iic (4 : ℝ), f n t) + (∫ t in Set.Ioi T, f n t)‖
    _ ≤ 1 * (‖∫ t in Set.Iic (4 : ℝ), f n t‖ + ‖∫ t in Set.Ioi T, f n t‖) :=
        mul_le_mul hinv_le (norm_add_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ (16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ * r ^ (-κ) * T ^ (κ - 1 / 2) +
          (88 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) *
            (T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) +
          2 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * T ^ (κ - 1 / 2)) := by
        rw [one_mul]; linarith
    _ ≤ ((16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ +
          90 * Real.sqrt (2 * Real.pi) * Real.exp 3) *
        r ^ (-κ) *
        (T ^ (κ - 1 / 2) + T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by
        have h1 : 0 ≤ (16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ * r ^ (-κ) *
            (T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by positivity
        have h2 : 0 ≤ 88 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) *
            T ^ (κ - 1 / 2) := by positivity
        have h3 : 0 ≤ 2 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) *
            (T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by positivity
        linarith

private lemma norm_integral_gammaMellinOsc_four_T_no_saddle {r κ T : ℝ} (hr : 0 < r)
    (hκ : κ ∈ Set.Icc (1 / 2 : ℝ) 2) (hT : 4 ≤ T)
    (hcase : T < 2 * Real.pi * r ∨ 2 * Real.pi * r ≤ 8 ∨ T - 2 * Real.sqrt T ≤ 2 * Real.pi * r) :
    ‖∫ t in (4 : ℝ)..T, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      324 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) *
        (T ^ (κ - 1 / 2) + T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by
  have hT_pos : 0 < T := by linarith
  have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h; linarith
  have hT_sqrt : T ^ κ = T ^ (κ + 1 / 2) / Real.sqrt T := by
    rw [Real.sqrt_eq_rpow, eq_div_iff (Real.rpow_pos_of_pos hT_pos _).ne',
      ← Real.rpow_add hT_pos]
  set A : ℝ := Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ)
  set M : ℝ := T ^ (κ - 1 / 2) + T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)
  have hA_nonneg : 0 ≤ A := by positivity
  have hdenom_pos : 0 < |T - 2 * Real.pi * r| + Real.sqrt T := by positivity
  have hgoal_eq : 324 * Real.sqrt (2 * Real.pi) * Real.exp 3 * r ^ (-κ) * M = 324 * A * M := by
    dsimp [A]; ring
  rw [hgoal_eq]
  have hM1 : T ^ (κ - 1 / 2) ≤ M := le_add_of_nonneg_right (by positivity)
  have hM2 : T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T) ≤ M :=
    le_add_of_nonneg_left (by positivity)
  by_cases hnear : |T - 2 * Real.pi * r| ≤ 2 * Real.sqrt T
  · have h2 := norm_integral_gammaMellinOsc_le_of_second_deriv hr hκ.1 hκ.2 le_rfl hT
    have hrat : T ^ κ ≤ 3 * M := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hM2 (by norm_num))
      rw [hT_sqrt, mul_div_assoc', div_le_div_iff₀ (Real.sqrt_pos.mpr hT_pos) hdenom_pos]
      nlinarith [Real.rpow_nonneg hT_pos.le (κ + 1 / 2)]
    calc ‖∫ t in (4 : ℝ)..T, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖
      _ ≤ 108 * A * T ^ κ := by simpa [A, mul_assoc] using h2
      _ ≤ 108 * A * (3 * M) := by gcongr
      _ = 324 * A * M := by ring
  · push Not at hnear
    by_cases hbig : 2 * T ≤ 2 * Real.pi * r
    · have hφ : ∀ t ∈ Set.Icc (4 : ℝ) T, (1 / 2 : ℝ) ≤ |Real.log (t / (2 * Real.pi * r))| := by
        intro t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        have hle : t / (2 * Real.pi * r) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith [ht.2]
        have hlog : Real.log (t / (2 * Real.pi * r)) ≤ -Real.log 2 := by
          calc Real.log (t / (2 * Real.pi * r)) ≤ Real.log (1 / 2) :=
                Real.log_le_log (by positivity) hle
            _ = -Real.log 2 := by rw [one_div, Real.log_inv]
        rw [abs_of_nonpos (by linarith [Real.log_pos one_lt_two])]; linarith
      have h1 := norm_integral_gammaMellinOsc_le_of_first_deriv hr hκ.1 hκ.2 le_rfl hT
        (by norm_num : (0 : ℝ) < 1 / 2) hφ
      have h1' : ‖∫ t in (4 : ℝ)..T, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          40 * A * T ^ (κ - 1 / 2) := by refine h1.trans_eq ?_; dsimp [A]; ring
      nlinarith [show 0 ≤ T ^ (κ - 1 / 2) by positivity]
    · push Not at hbig
      by_cases hgt : T < 2 * Real.pi * r
      · set δ : ℝ := (2 * Real.pi * r - T) / (2 * T)
        have hδ_pos : 0 < δ := by dsimp [δ]; positivity
        have hφ : ∀ t ∈ Set.Icc (4 : ℝ) T, δ ≤ |Real.log (t / (2 * Real.pi * r))| := by
          intro t ht
          have ht_pos : 0 < t := by linarith [ht.1]
          have hle : t / (2 * Real.pi * r) ≤ 1 - δ := by
            have h1 : t / (2 * Real.pi * r) ≤ T / (2 * Real.pi * r) :=
              div_le_div_of_nonneg_right ht.2 (by positivity)
            have h2 : δ ≤ 1 - T / (2 * Real.pi * r) := by
              dsimp [δ]
              have hne : 2 * Real.pi * r ≠ 0 := by positivity
              have heq : 1 - T / (2 * Real.pi * r) = (2 * Real.pi * r - T) / (2 * Real.pi * r) := by
                field_simp [hne]
              rw [heq]
              exact div_le_div_of_nonneg_left (by linarith) (by positivity) hbig.le
            linarith
          have hlog : Real.log (t / (2 * Real.pi * r)) ≤ -δ := by
            linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < t / (2 * Real.pi * r))]
          rw [abs_of_nonpos (by linarith)]; linarith
        have h1 := norm_integral_gammaMellinOsc_le_of_first_deriv hr hκ.1 hκ.2 le_rfl hT hδ_pos hφ
        have habs : |T - 2 * Real.pi * r| = 2 * Real.pi * r - T := by
          rw [abs_of_neg (by linarith)]; ring
        have hgap : |T - 2 * Real.pi * r| + Real.sqrt T ≤ 2 * (2 * Real.pi * r - T) := by
          rw [habs] at hnear ⊢; linarith
        have hTpow : T ^ (κ - 1 / 2) * T = T ^ (κ + 1 / 2) := by
          rw [← Real.rpow_add_one hT_pos.ne']; congr 1; ring
        have hinv : 1 / (2 * Real.pi * r - T) ≤ 2 / (|T - 2 * Real.pi * r| + Real.sqrt T) := by
          rw [div_le_div_iff₀ (by linarith) hdenom_pos]; linarith
        calc ‖∫ t in (4 : ℝ)..T, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖
          _ ≤ 20 * A * T ^ (κ - 1 / 2) / δ := by simpa [A, mul_assoc] using h1
          _ = 40 * A * T ^ (κ + 1 / 2) * (1 / (2 * Real.pi * r - T)) := by
              rw [← hTpow]; dsimp [δ]; field_simp [hT_pos.ne', (sub_pos.mpr hgt).ne']; ring
          _ ≤ 40 * A * T ^ (κ + 1 / 2) * (2 / (|T - 2 * Real.pi * r| + Real.sqrt T)) :=
              mul_le_mul_of_nonneg_left hinv (by positivity)
          _ = 80 * A * (T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by ring
          _ ≤ 324 * A * M := by nlinarith [show 0 ≤ M by positivity]
      · push Not at hgt
        have hsmall : 2 * Real.pi * r ≤ 8 := by
          rcases hcase with h1 | h2 | h3
          · linarith
          · exact h2
          · rw [abs_of_nonneg (by linarith)] at hnear; linarith
        set b : ℝ := min T 16
        have hb4 : 4 ≤ b := le_min hT (by norm_num)
        have hbT : b ≤ T := min_le_left _ _
        have hcont := continuous_gammaMellinOsc_vertical hr (by linarith [hκ.1] : 0 < κ)
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hcont.intervalIntegrable 4 b) (hcont.intervalIntegrable b T)]
        have hpart1 : ‖∫ t in (4 : ℝ)..b, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            12 * A * T ^ (κ - 1 / 2) := by
          have hpt : ∀ t ∈ Set.uIoc (4 : ℝ) b,
              ‖gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ A * T ^ (κ - 1 / 2) := by
            intro t ht
            rw [Set.uIoc_of_le hb4] at ht
            have hosc := norm_gammaMellinOsc_le hr ⟨by linarith [hκ.1], hκ.2⟩ ht.1.le
            have htpow : t ^ (κ - 1 / 2) ≤ T ^ (κ - 1 / 2) :=
              Real.rpow_le_rpow (by linarith [ht.1]) (ht.2.trans hbT) (by linarith [hκ.1])
            calc ‖gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖
              _ ≤ A * t ^ (κ - 1 / 2) := by simpa [A, mul_assoc] using hosc
              _ ≤ A * T ^ (κ - 1 / 2) := by gcongr
          have hlen : |b - 4| ≤ 12 := by
            rw [abs_of_nonneg (by linarith)]; linarith [min_le_right T 16]
          calc ‖∫ t in (4 : ℝ)..b, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖
            _ ≤ A * T ^ (κ - 1 / 2) * |b - 4| :=
                intervalIntegral.norm_integral_le_of_norm_le_const hpt
            _ ≤ A * T ^ (κ - 1 / 2) * 12 := mul_le_mul_of_nonneg_left hlen (by positivity)
            _ = 12 * A * T ^ (κ - 1 / 2) := by ring
        have hpart2 : ‖∫ t in b..T, gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)‖ ≤
            40 * A * T ^ (κ - 1 / 2) := by
          by_cases hT16 : T ≤ 16
          · dsimp only [b]; rw [min_eq_left hT16, intervalIntegral.integral_same, norm_zero]
            positivity
          · push Not at hT16
            dsimp only [b]; rw [min_eq_right hT16.le]
            have hφ : ∀ t ∈ Set.Icc (16 : ℝ) T,
                (1 / 2 : ℝ) ≤ |Real.log (t / (2 * Real.pi * r))| := by
              intro t ht
              have hge2 : (2 : ℝ) ≤ t / (2 * Real.pi * r) := by
                rw [le_div_iff₀ (by positivity)]; linarith [ht.1]
              exact (hlog2_ge.trans (Real.log_le_log zero_lt_two hge2)).trans (le_abs_self _)
            have h1 := norm_integral_gammaMellinOsc_le_of_first_deriv hr hκ.1 hκ.2 (by norm_num)
              hT16.le (by norm_num : (0 : ℝ) < 1 / 2) hφ
            refine h1.trans_eq ?_; dsimp [A]; ring
        have hsum := (norm_add_le _ _).trans (add_le_add hpart1 hpart2)
        nlinarith [show 0 ≤ T ^ (κ - 1 / 2) by positivity]

/-- **Milinovich–Ng stationary-phase integral** (M. B. Milinovich and N. Ng (2014),
"Lower bounds for moments of `ζ'(ρ)`", *Int. Math. Res. Not. IMRN* (12), 3190–3216, Lemma 5.2;
J. B. Conrey, A. Ghosh, and S. M. Gonek (1998), "Simple zeros of the Riemann zeta-function",
*Proc. London Math. Soc. (3)* 76 (3), 497–522, Lemma 2; S. M. Gonek (1984), "Mean values of the
Riemann zeta function and its derivatives", *Invent. Math.* 75 (1), 123–141, Lemma 2): for every
`κ₀ ≥ 1 / 2`, there exists `C > 0` such that uniformly for `r > 0`, `κ₀ ≤ κ ≤ 2`, and `T ≥ 2`,
`(1 / (2 π i)) ∫_{κ + i}^{κ + iT} χ(1 - s) r^{-s} ds` equals `1_{[0, T/(2π)]}(r) e^{-2π i r}`
up to `C r^{-κ} (T^{κ - 1/2} + T^{κ + 1/2} / (|T - 2 π r| + √T))`. -/
theorem milinovich_ng_stationary_phase_integral :
    ∀ {κ₀ : ℝ}, 1 / 2 ≤ κ₀ → ∃ C > 0, ∀ {r κ T : ℝ},
      0 < r → κ₀ ≤ κ → κ ≤ 2 → 2 ≤ T →
        ‖(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (∫ t in (1 : ℝ)..T,
              zetaChi (1 - ((κ : ℂ) + (t : ℂ) * Complex.I)) *
                (r : ℂ) ^ (-((κ : ℂ) + (t : ℂ) * Complex.I)) * Complex.I) -
          (if r ≤ T / (2 * Real.pi) then
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))
          else 0)‖ ≤
          C * r ^ (-κ) * (T ^ (κ - 1 / 2) +
            T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) := by
  intro κ₀ hκ₀
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_real_Gamma_bound
  set C : ℝ := (20 * Real.pi + 67 * Real.exp (2 * Real.pi)) * C₀ +
    324 * Real.sqrt (2 * Real.pi) * Real.exp 3 + 4
  refine ⟨C, by positivity, fun {r κ T} hr hκ₀_le hκ2 hT2 ↦ ?_⟩
  have hκ_mem : κ ∈ Set.Icc (1 / 2 : ℝ) 2 := ⟨hκ₀.trans hκ₀_le, hκ2⟩
  have hκ_mem' : κ ∈ Set.Icc (1 / 4 : ℝ) 2 := ⟨by linarith [hκ_mem.1], hκ2⟩
  have hT_pos : 0 < T := by linarith
  have h1_le_Tpow : 1 ≤ T ^ (κ - 1 / 2) :=
    Real.one_le_rpow (by linarith) (by linarith [hκ_mem.1])
  have hinv_le : (2 * Real.pi)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]; right; linarith [Real.pi_gt_three]
  set E : ℝ := r ^ (-κ) * (T ^ (κ - 1 / 2) +
    T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T))
  have hE_nonneg : 0 ≤ E := by positivity
  have hE0 : r ^ (-κ) ≤ E :=
    (le_mul_of_one_le_right (by positivity) h1_le_Tpow).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
  have hnorm_e : ‖Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hpow_le2 : r ≤ 2 → (1 / 4 : ℝ) ≤ r ^ (-κ) := fun hr_le2 ↦ by
    rw [Real.rpow_neg hr.le, one_div, inv_le_inv₀ (by norm_num) (Real.rpow_pos_of_pos hr κ)]
    exact (Real.rpow_le_rpow hr.le hr_le2 (by linarith [hκ_mem.1])).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hκ2).trans (by norm_num))
  set gOsc : ℝ → ℂ := fun t ↦ gammaMellinOsc r ((κ : ℂ) + (t : ℂ) * Complex.I)
  set gConj : ℝ → ℂ := fun t ↦ gammaMellinConj r ((κ : ℂ) + (t : ℂ) * Complex.I)
  set ind : ℂ := if r ≤ T / (2 * Real.pi) then
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ)) else 0
  have hsplit_int :
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          (∫ t in (1 : ℝ)..T,
            zetaChi (1 - ((κ : ℂ) + (t : ℂ) * Complex.I)) *
              (r : ℂ) ^ (-((κ : ℂ) + (t : ℂ) * Complex.I)) * Complex.I) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..T, gOsc t) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..T, gConj t) := by
    rw [intervalIntegral.integral_mul_const]
    have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
    have hfactor : ∀ z : ℂ, (1 / (2 * (Real.pi : ℂ) * Complex.I)) * (z * Complex.I) =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * z := fun z ↦ by
      push_cast; field_simp [Complex.I_ne_zero, h2pi]
    rw [hfactor, ← mul_add, ← intervalIntegral.integral_add
      ((continuous_gammaMellinOsc_vertical hr (by linarith [hκ_mem.1])).intervalIntegrable 1 T)
      ((continuous_gammaMellinConj_vertical hr (by linarith [hκ_mem.1])).intervalIntegrable 1 T)]
    congr 1
    exact intervalIntegral.integral_congr fun t _ ↦ zetaChi_mul_cpow_eq_gammaMellin_add hr _
  have hconj_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..T, gConj t)‖ ≤ C₀ * E := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbd := norm_integral_gammaMellinConj_le hC₀ hr hκ_mem' (by linarith : (1 : ℝ) ≤ T)
    have h2pi : 2 / Real.pi ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
    calc (2 * Real.pi)⁻¹ * ‖∫ t in (1 : ℝ)..T, gConj t‖
      _ ≤ 1 * ((2 / Real.pi) * C₀ * r ^ (-κ)) :=
          mul_le_mul hinv_le hbd (norm_nonneg _) zero_le_one
      _ ≤ 1 * (1 * C₀ * r ^ (-κ)) := by gcongr
      _ = C₀ * r ^ (-κ) := by ring
      _ ≤ C₀ * E := mul_le_mul_of_nonneg_left hE0 hC₀_pos.le
  have hCE : C * r ^ (-κ) * (T ^ (κ - 1 / 2) +
      T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) = C * E := by dsimp [E]; ring
  rw [hsplit_int, hCE]
  by_cases hT4 : T ≤ 4
  · have hosc_low : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..T, gOsc t)‖ ≤
        3 * C₀ * Real.exp (2 * Real.pi) * E := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hbd := norm_integral_gammaMellinOsc_low_le hC₀ hr hκ_mem' (by linarith) hT4
      calc (2 * Real.pi)⁻¹ * ‖∫ t in (1 : ℝ)..T, gOsc t‖
        _ ≤ 1 * (3 * C₀ * Real.exp (2 * Real.pi) * r ^ (-κ)) :=
            mul_le_mul hinv_le hbd (norm_nonneg _) zero_le_one
        _ ≤ 3 * C₀ * Real.exp (2 * Real.pi) * E := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hE0 (by positivity)
    have hind_bd : ‖ind‖ ≤ 4 * E := by
      dsimp only [ind]; split_ifs with hrT
      · rw [hnorm_e]
        have hr_le2 : r ≤ 2 := by
          have : T / (2 * Real.pi) ≤ 2 := by
            rw [div_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
          linarith
        linarith [hpow_le2 hr_le2]
      · rw [norm_zero]; positivity
    have htri : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..T, gOsc t) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..T, gConj t) - ind‖ ≤
        (3 * C₀ * Real.exp (2 * Real.pi) + C₀ + 4) * E := by
      have h1 := (norm_sub_le _ _).trans
        (add_le_add ((norm_add_le _ _).trans (add_le_add hosc_low hconj_bd)) hind_bd)
      linarith
    refine htri.trans (mul_le_mul_of_nonneg_right ?_ hE_nonneg)
    dsimp [C]
    nlinarith [Real.pi_gt_three, Real.exp_pos (2 * Real.pi), Real.sqrt_nonneg (2 * Real.pi),
      Real.exp_pos 3]
  · push Not at hT4
    have hcont := continuous_gammaMellinOsc_vertical hr (by linarith [hκ_mem.1] : 0 < κ)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 1 4) (hcont.intervalIntegrable 4 T), mul_add]
    have hlow_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..4, gOsc t)‖ ≤
        3 * C₀ * Real.exp (2 * Real.pi) * E := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have hbd := norm_integral_gammaMellinOsc_low_le hC₀ hr hκ_mem' (by norm_num) le_rfl
      calc (2 * Real.pi)⁻¹ * ‖∫ t in (1 : ℝ)..4, gOsc t‖
        _ ≤ 1 * (3 * C₀ * Real.exp (2 * Real.pi) * r ^ (-κ)) :=
            mul_le_mul hinv_le hbd (norm_nonneg _) zero_le_one
        _ ≤ 3 * C₀ * Real.exp (2 * Real.pi) * E := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left hE0 (by positivity)
    have hrearr :
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..4, gOsc t) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (4 : ℝ)..T, gOsc t) +
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..T, gConj t) - ind =
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (4 : ℝ)..T, gOsc t) - ind) +
          (((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..4, gOsc t) +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (1 : ℝ)..T, gConj t)) := by ring
    rw [hrearr]
    have hmain_bd :
        ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (4 : ℝ)..T, gOsc t) - ind‖ ≤
          ((16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ +
            324 * Real.sqrt (2 * Real.pi) * Real.exp 3 + 4) * E := by
      by_cases hD : 8 < 2 * Real.pi * r ∧ 2 * Real.pi * r < T - 2 * Real.sqrt T
      · have hrT : r ≤ T / (2 * Real.pi) := by
          rw [le_div_iff₀ (by positivity)]; linarith [hD.2, Real.sqrt_nonneg T]
        simp only [ind, hrT, ↓reduceIte]
        have hDbd := norm_integral_gammaMellinOsc_sub_exp_case_D hC₀ hr hκ_mem hD.1 hD.2
        have hDbd' : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (4 : ℝ)..T, gOsc t) -
            Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (r : ℂ))‖ ≤
            ((16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ +
              90 * Real.sqrt (2 * Real.pi) * Real.exp 3) * E := by
          simpa [gOsc, E, mul_assoc] using hDbd
        refine hDbd'.trans (mul_le_mul_of_nonneg_right ?_ hE_nonneg)
        nlinarith [Real.sqrt_nonneg (2 * Real.pi), Real.exp_pos 3]
      · have hcase : T < 2 * Real.pi * r ∨ 2 * Real.pi * r ≤ 8 ∨
            T - 2 * Real.sqrt T ≤ 2 * Real.pi * r := by
          by_cases h1 : 8 < 2 * Real.pi * r
          · right; right; exact not_lt.mp fun h2 ↦ hD ⟨h1, h2⟩
          · right; left; exact not_lt.mp h1
        have hosc4 := norm_integral_gammaMellinOsc_four_T_no_saddle hr hκ_mem hT4.le hcase
        have hosc4' : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t in (4 : ℝ)..T, gOsc t)‖ ≤
            324 * Real.sqrt (2 * Real.pi) * Real.exp 3 * E := by
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          calc (2 * Real.pi)⁻¹ * ‖∫ t in (4 : ℝ)..T, gOsc t‖
            _ ≤ 1 * (324 * Real.sqrt (2 * Real.pi) * Real.exp 3 * E) :=
                mul_le_mul hinv_le (by simpa [gOsc, E, mul_assoc] using hosc4)
                  (norm_nonneg _) zero_le_one
            _ = 324 * Real.sqrt (2 * Real.pi) * Real.exp 3 * E := one_mul _
        have hind4 : ‖ind‖ ≤ 4 * E := by
          dsimp only [ind]; split_ifs with hrT
          · rw [hnorm_e]
            have hrT' : 2 * Real.pi * r ≤ T := by
              rwa [le_div_iff₀ (by positivity), mul_comm] at hrT
            by_cases h8 : 2 * Real.pi * r ≤ 8
            · linarith [hpow_le2 (by nlinarith [Real.pi_gt_three])]
            · push Not at h8
              have hgap : T - 2 * Real.pi * r ≤ 2 * Real.sqrt T := by
                linarith [not_lt.mp fun h2 ↦ hD ⟨h8, h2⟩]
              have habs : |T - 2 * Real.pi * r| + Real.sqrt T ≤ 3 * Real.sqrt T := by
                rw [abs_of_nonneg (by linarith)]; linarith
              have hT_div : (1 : ℝ) ≤ r ^ (-κ) * T ^ κ := by
                rw [Real.rpow_neg hr.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hr κ)]
                exact Real.rpow_le_rpow hr.le (by nlinarith [Real.pi_gt_three])
                  (by linarith [hκ_mem.1])
              have hT_sqrt : T ^ κ = T ^ (κ + 1 / 2) / Real.sqrt T := by
                rw [Real.sqrt_eq_rpow, eq_div_iff (Real.rpow_pos_of_pos hT_pos _).ne',
                  ← Real.rpow_add hT_pos]
              have hE2 : r ^ (-κ) * (T ^ (κ + 1 / 2) / (|T - 2 * Real.pi * r| + Real.sqrt T)) ≤
                  E :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
              have h13 : (1 / 3 : ℝ) * (r ^ (-κ) * T ^ κ) ≤ E := by
                refine le_trans ?_ hE2
                rw [hT_sqrt, show (1 / 3 : ℝ) * (r ^ (-κ) * (T ^ (κ + 1 / 2) / Real.sqrt T)) =
                  r ^ (-κ) * (T ^ (κ + 1 / 2) / (3 * Real.sqrt T)) by ring]
                exact mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (by positivity) (by positivity) habs) (by positivity)
              linarith
          · rw [norm_zero]; positivity
        have hpos_extra : 0 ≤ (16 * Real.pi + 64 * Real.exp (2 * Real.pi)) * C₀ * E := by
          positivity
        linarith [(norm_sub_le _ _).trans (add_le_add hosc4' hind4)]
    have hcomb := (norm_add_le _ _).trans
      (add_le_add hmain_bd ((norm_add_le _ _).trans (add_le_add hlow_bd hconj_bd)))
    have hpos_diff : 0 ≤ (4 * Real.pi - 1) * C₀ * E :=
      mul_nonneg (mul_nonneg (by linarith [Real.pi_gt_three]) hC₀_pos.le) hE_nonneg
    dsimp [C] at hcomb ⊢
    linarith

/-! ## Section 2: Coprime Pair Factorization, Off-Diagonal Zero Moment, and Gonek's Corollary -/

/-- Unique coprime factorization of a pair of positive natural numbers `(m, n)` into
`(d, (L, N₀))` with `d = gcd m n > 0`, `L > 0`, `N₀ > 0`, `Nat.Coprime L N₀`, `m = d * L`, and
`n = d * N₀`. -/
theorem exists_unique_coprime_mul_eq {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃! x : ℕ × (ℕ × ℕ), Nat.Coprime x.2.1 x.2.2 ∧ 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2 ∧
      m = x.1 * x.2.1 ∧ n = x.1 * x.2.2 := by
  let d : ℕ := Nat.gcd m n
  let L : ℕ := m / d
  let N₀ : ℕ := n / d
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left n hm
  have hm_eq : m = d * L := (Nat.mul_div_cancel' (Nat.gcd_dvd_left m n)).symm
  have hn_eq : n = d * N₀ := (Nat.mul_div_cancel' (Nat.gcd_dvd_right m n)).symm
  have hL_pos : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm_eq; omega
  have hN₀_pos : 0 < N₀ := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hn_eq; omega
  have hcop : Nat.Coprime L N₀ := Nat.coprime_div_gcd_div_gcd hd_pos
  refine ⟨(d, (L, N₀)), ⟨hcop, hd_pos, hL_pos, hN₀_pos, hm_eq, hn_eq⟩, ?_⟩
  rintro ⟨d', ⟨L', N₀'⟩⟩ ⟨hcop', hd'_pos, _, _, hm', hn'⟩
  have hd_eq : d' = d := by
    have hgcd : Nat.gcd m n = d' * Nat.gcd L' N₀' := by
      rw [hm', hn', Nat.gcd_mul_left]
    rw [hcop'.gcd_eq_one, mul_one] at hgcd
    exact hgcd.symm
  have hL_eq : L' = L := Nat.mul_left_cancel hd'_pos (by rw [← hm', hm_eq, hd_eq])
  have hN₀_eq : N₀' = N₀ := Nat.mul_left_cancel hd'_pos (by rw [← hn', hn_eq, hd_eq])
  exact Prod.ext hd_eq (Prod.ext hL_eq hN₀_eq)

/-- **Milinovich–Ng conditional off-diagonal zero-moment asymptotic** (M. B. Milinovich and N. Ng
(2014), "Lower bounds for moments of `ζ'(ρ)`", *Int. Math. Res. Not. IMRN* (12), 3190–3216,
Proposition 5.3): assuming `RiemannHypothesis`, for any `0 < δ < 1 / 2` and `ε > 0`, there exists
`C > 0` such that for all `T ≥ 2 π`, `A ≥ 0`, Dirichlet polynomials
`A(s) = ∑_{1 ≤ m ≤ M} α_m m^{-s}` and `B(s) = ∑_{1 ≤ n ≤ N} β_n n^{-s}` of lengths
`M, N ≤ T^{1 / 2 - δ}` with `‖α_m‖, ‖β_n‖ ≤ A T^ε`, the weighted zero sum
`∑_{0 < Im ρ ≤ T} m_ρ ζ'(ρ) A(ρ) B(1 - ρ)` equals `mainRight - mainLeftConj` up to
`C * ((1 + A^2) * T^{1 - δ / 2 + 2 ε} + offDiagErr + nonPrincipalErr)`, where `offDiagErr` tracks
the `L ≥ 2` principal-character residues (`Λ₂(L) + Λ(L) log T`) and `nonPrincipalErr` isolates the
non-principal character exponential-sum remainder weighted by
`PaperLib.DirichletCharacter.nonPrincipalExpKernel L N₀ k` (`e(k N₀ / L) - c_L(k) / φ(L)`). -/
megatheorem milinovich_ng_off_diagonal_zero_moment
    (hRH : ∀ s : ℂ, riemannZeta s = 0 → (¬ ∃ n : ℕ, s = -2 * (n + 1)) → s ≠ 1 → s.re = 1 / 2) :
    ∀ {δ ε : ℝ}, 0 < δ → δ < 1 / 2 → 0 < ε → ∃ C > 0, ∀ {T A : ℝ} {M N : ℕ} (α β : ℕ → ℂ),
      2 * Real.pi ≤ T → 0 ≤ A → (M : ℝ) ≤ T ^ (1 / 2 - δ) → (N : ℝ) ≤ T ^ (1 / 2 - δ) →
      (∀ m ∈ Finset.Icc 1 M, ‖α m‖ ≤ A * T ^ ε) → (∀ n ∈ Finset.Icc 1 N, ‖β n‖ ≤ A * T ^ ε) →
      let L_T : ℝ := Real.log (T / (2 * Real.pi)); let γ₀ : ℝ := Real.eulerMascheroniConstant
      let γ₁ : ℝ := -(deriv riemannZeta₀ 1).re
      let mainRight : ℂ := ((T / (2 * Real.pi) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 (N / m), (α m * β (m * r) / ((m * r : ℕ) : ℂ)) *
          ((((L_T ^ 2 - 2 * L_T + 2) - 2 * (L_T - 1) * Real.log r + (∑ d ∈ r.divisors,
            ArithmeticFunction.vonMangoldt d * Real.log ((r / d : ℕ) : ℝ))) : ℝ) : ℂ)
      let mainLeftConj : ℂ := ((T / (4 * Real.pi) : ℝ) : ℂ) *
        ∑ m ∈ Finset.Icc 1 M, ∑ r ∈ Finset.Icc 1 (N / m), (α m * β (m * r) / ((m * r : ℕ) : ℂ)) *
          ((((L_T - Real.log r) ^ 2 - 2 * (1 + γ₀) * (L_T - Real.log r) +
            2 * (1 + γ₀ + γ₀ ^ 2 + 3 * γ₁) : ℝ) : ℂ))
      let offDiagErr : ℝ := T * ∑ L ∈ Finset.Icc 2 M,
        ∑ N₀ ∈ (Finset.Icc 1 N).filter (Nat.Coprime L),
          ((vonMangoldtTwo L + ArithmeticFunction.vonMangoldt L * Real.log T) /
            ((L : ℝ) * (N₀ : ℝ))) *
            ‖∑ d ∈ Finset.Icc 1 (min (M / L) (N / N₀)), α (d * L) * β (d * N₀) / (d : ℂ)‖
      let nonPrincipalErr : ℝ := ‖∑ L ∈ Finset.Icc 2 M,
        ∑ N₀ ∈ (Finset.Icc 1 N).filter (Nat.Coprime L),
          ((∑ d ∈ Finset.Icc 1 (min (M / L) (N / N₀)), α (d * L) * β (d * N₀) / (d : ℂ)) /
            (L : ℂ)) * ∑ k ∈ Finset.Icc 1 ⌊(L : ℝ) * T / (2 * Real.pi * (N₀ : ℝ))⌋₊,
            (((∑ d ∈ k.divisors, ArithmeticFunction.vonMangoldt d *
                Real.log ((k / d : ℕ) : ℝ)) : ℝ) : ℂ) *
              PaperLib.DirichletCharacter.nonPrincipalExpKernel L N₀ k‖
      ‖(∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ *
            (∑ m ∈ Finset.Icc 1 M, α m * (m : ℂ) ^ (-ρ)) *
            (∑ n ∈ Finset.Icc 1 N, β n * (n : ℂ) ^ (-(1 - ρ)))) - (mainRight - mainLeftConj)‖ ≤
        C * ((1 + A ^ 2) * T ^ (1 - δ / 2 + 2 * ε) + offDiagErr + nonPrincipalErr)

private lemma offDiagonalZeroMoment_nonvacuous :
    ∃ (δ ε T A : ℝ) (M N : ℕ),
      0 < δ ∧ δ < 1 / 2 ∧ 0 < ε ∧ 2 * Real.pi ≤ T ∧ 0 ≤ A ∧
      (M : ℝ) ≤ T ^ (1 / 2 - δ) ∧ (N : ℝ) ≤ T ^ (1 / 2 - δ) ∧
      (∀ m ∈ Finset.Icc 1 M, ‖(1 : ℂ)‖ ≤ A * T ^ ε) ∧
      (∀ n ∈ Finset.Icc 1 N, ‖(1 : ℂ)‖ ≤ A * T ^ ε) := by
  refine ⟨1 / 4, 1 / 16, 100, 1, 2, 2, by norm_num, by norm_num, by norm_num,
    by linarith [Real.pi_lt_four], zero_le_one, ?_, ?_, ?_, ?_⟩
  · have hpow : ((2 : ℝ) ^ (4 : ℕ)) ≤ (100 : ℝ) := by norm_num
    have hroot := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at hroot
    refine (by norm_num : ((2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((4 : ℕ) * (1 / 4 : ℝ))).trans
      (hroot.trans_eq (by congr 1; norm_num))
  · have hpow : ((2 : ℝ) ^ (4 : ℕ)) ≤ (100 : ℝ) := by norm_num
    have hroot := Real.rpow_le_rpow (by positivity) hpow (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast (2 : ℝ) 4, ← Real.rpow_mul (by norm_num)] at hroot
    refine (by norm_num : ((2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((4 : ℕ) * (1 / 4 : ℝ))).trans
      (hroot.trans_eq (by congr 1; norm_num))
  · intro _ _
    simp only [norm_one, one_mul]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  · intro _ _
    simp only [norm_one, one_mul]
    exact Real.one_le_rpow (by norm_num) (by norm_num)

/-- **Gonek's first discrete derivative moment asymptotic**: assuming `RiemannHypothesis`,
there exist `C > 0` and `T₀ ≥ 2` such that for all `T ≥ T₀`,
`‖∑_{0 < Im ρ ≤ T} m_ρ ζ'(ρ) - (T / (4 π)) (log T)^2‖ ≤ C * T * log T`. -/
@[megatheorem_corollary]
theorem gonek_first_deriv_moment_asymptotic (hRH : RiemannHypothesis) :
    ∃ C > 0, ∃ T₀ ≥ (2 : ℝ), ∀ T : ℝ, T₀ ≤ T →
      ‖(∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
          (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ) -
        ((T / (4 * Real.pi) * (Real.log T) ^ 2 : ℝ) : ℂ)‖ ≤ C * T * Real.log T := by
  obtain ⟨C₁, hC₁_pos, hMN⟩ :=
    milinovich_ng_off_diagonal_zero_moment hRH (δ := 1 / 4) (ε := 1 / 16)
      (by norm_num) (by norm_num) (by norm_num)
  let c₀ : ℝ := Real.log (2 * Real.pi)
  let γ₀ : ℝ := Real.eulerMascheroniConstant
  let γ₁ : ℝ := -(deriv riemannZeta₀ 1).re
  let c₂ : ℝ := 2 * (1 + γ₀ + γ₀ ^ 2 + 3 * γ₁)
  let K : ℝ := 2 * |c₀| + 2 * |1 - γ₀| + c₀ ^ 2 + 2 * |1 - γ₀| * |c₀| + |4 - c₂|
  refine ⟨2 * C₁ + K / (4 * Real.pi), by positivity, 2 * Real.pi,
    by linarith [Real.pi_gt_d2], fun T hT₀ ↦ ?_⟩
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hT_pos : 0 < T := by linarith
  have h1_le_T : (1 : ℝ) ≤ T := by linarith [Real.pi_gt_d2]
  have hlogT_ge_one : 1 ≤ Real.log T := by
    have hexp_le : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9, Real.pi_gt_d2]
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp_le
  have h1_le_T_pow_delta : ((1 : ℕ) : ℝ) ≤ T ^ (1 / 2 - (1 / 4 : ℝ)) := by
    simpa using Real.one_le_rpow h1_le_T (by norm_num : (0 : ℝ) ≤ 1 / 2 - 1 / 4)
  have h1_le_T_pow_eps : ∀ k ∈ Finset.Icc 1 1, ‖(1 : ℂ)‖ ≤ (1 : ℝ) * T ^ (1 / 16 : ℝ) := by
    intro _ _
    simp only [norm_one, one_mul]
    exact Real.one_le_rpow h1_le_T (by norm_num : (0 : ℝ) ≤ 1 / 16)
  have hbound := hMN (T := T) (A := 1) (M := 1) (N := 1) (fun _ ↦ 1) (fun _ ↦ 1)
    hT₀ zero_le_one h1_le_T_pow_delta h1_le_T_pow_delta h1_le_T_pow_eps h1_le_T_pow_eps
  dsimp only at hbound
  have hIcc21 : Finset.Icc 2 1 = ∅ := by decide
  have hIcc11 : Finset.Icc 1 1 = {1} := Finset.Icc_self 1
  have hdiv11 : (1 : ℕ) / 1 = 1 := Nat.div_self zero_lt_one
  rw [hIcc21, hIcc11] at hbound
  simp only [Finset.sum_empty, norm_zero, mul_zero, add_zero, Finset.sum_singleton, hdiv11,
    hIcc11, Nat.cast_one, one_mul, mul_one, Complex.one_cpow, div_one, Real.log_one, sub_zero,
    Nat.divisors_one, ArithmeticFunction.vonMangoldt_apply_one] at hbound
  have hexp : (1 - (1 / 4 : ℝ) / 2 + 2 * (1 / 16)) = 1 := by norm_num
  rw [hexp, Real.rpow_one] at hbound
  have hL_T : Real.log (T / (2 * Real.pi)) = Real.log T - c₀ :=
    Real.log_div hT_pos.ne' (by positivity)
  set S : ℂ := ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc T,
    (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℂ) * deriv riemannZeta ρ
  let L_T : ℝ := Real.log (T / (2 * Real.pi))
  have hL_T' : L_T = Real.log T - c₀ := hL_T
  have hmain_eq :
      ((T / (2 * Real.pi) : ℝ) : ℂ) * (((L_T ^ 2 - 2 * L_T + 2 : ℝ) : ℂ)) -
        ((T / (4 * Real.pi) : ℝ) : ℂ) *
          (((L_T ^ 2 - 2 * (1 + γ₀) * L_T + c₂ : ℝ) : ℂ)) =
        ((T / (4 * Real.pi) * (L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hmain_eq] at hbound
  have hbound' :
      ‖S - ((T / (4 * Real.pi) * (L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) : ℝ) : ℂ)‖ ≤
        2 * C₁ * T := by
    calc ‖S - ((T / (4 * Real.pi) * (L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) : ℝ) : ℂ)‖
      _ ≤ C₁ * ((1 + (1 : ℝ) ^ 2) * T) := hbound
      _ = 2 * C₁ * T := by ring
  have halg : (Real.log T - c₀) ^ 2 - 2 * (1 - γ₀) * (Real.log T - c₀) + (4 - c₂) -
      (Real.log T) ^ 2 =
      -2 * c₀ * Real.log T - 2 * (1 - γ₀) * Real.log T +
        (c₀ ^ 2 + 2 * (1 - γ₀) * c₀ + (4 - c₂)) := by ring
  have habs_poly : |L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂) - (Real.log T) ^ 2| ≤
      K * Real.log T := by
    rw [hL_T', halg]
    have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hlogT_ge_one
    have h1 : |-2 * c₀ * Real.log T| = 2 * |c₀| * Real.log T := by
      rw [show -2 * c₀ * Real.log T = (-2) * (c₀ * Real.log T) by ring,
        abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two, abs_of_pos hlogT_pos]; ring
    have h2 : |2 * (1 - γ₀) * Real.log T| = 2 * |1 - γ₀| * Real.log T := by
      rw [show 2 * (1 - γ₀) * Real.log T = 2 * ((1 - γ₀) * Real.log T) by ring,
        abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos hlogT_pos]; ring
    have hconst_le : |c₀ ^ 2 + 2 * (1 - γ₀) * c₀ + (4 - c₂)| ≤
        c₀ ^ 2 + 2 * |1 - γ₀| * |c₀| + |4 - c₂| := by
      calc |c₀ ^ 2 + 2 * (1 - γ₀) * c₀ + (4 - c₂)|
        _ ≤ |c₀ ^ 2 + 2 * (1 - γ₀) * c₀| + |4 - c₂| := abs_add_le _ _
        _ ≤ |c₀ ^ 2| + |2 * (1 - γ₀) * c₀| + |4 - c₂| := by gcongr; exact abs_add_le _ _
        _ = c₀ ^ 2 + 2 * |1 - γ₀| * |c₀| + |4 - c₂| := by
          rw [abs_sq, show 2 * (1 - γ₀) * c₀ = 2 * ((1 - γ₀) * c₀) by ring,
            abs_mul, abs_mul, abs_of_pos zero_lt_two]; ring
    have h3 : |c₀ ^ 2 + 2 * (1 - γ₀) * c₀ + (4 - c₂)| ≤
        (c₀ ^ 2 + 2 * |1 - γ₀| * |c₀| + |4 - c₂|) * Real.log T := by
      calc |c₀ ^ 2 + 2 * (1 - γ₀) * c₀ + (4 - c₂)|
        _ ≤ (c₀ ^ 2 + 2 * |1 - γ₀| * |c₀| + |4 - c₂|) * 1 := by simpa using hconst_le
        _ ≤ (c₀ ^ 2 + 2 * |1 - γ₀| * |c₀| + |4 - c₂|) * Real.log T :=
          mul_le_mul_of_nonneg_left hlogT_ge_one (by positivity)
    calc |-2 * c₀ * Real.log T - 2 * (1 - γ₀) * Real.log T +
            (c₀ ^ 2 + 2 * (1 - γ₀) * c₀ + (4 - c₂))|
      _ ≤ |-2 * c₀ * Real.log T - 2 * (1 - γ₀) * Real.log T| +
            |c₀ ^ 2 + 2 * (1 - γ₀) * c₀ + (4 - c₂)| := abs_add_le _ _
      _ ≤ |-2 * c₀ * Real.log T| + |2 * (1 - γ₀) * Real.log T| +
            |c₀ ^ 2 + 2 * (1 - γ₀) * c₀ + (4 - c₂)| := by gcongr; exact abs_sub _ _
      _ ≤ 2 * |c₀| * Real.log T + 2 * |1 - γ₀| * Real.log T +
            (c₀ ^ 2 + 2 * |1 - γ₀| * |c₀| + |4 - c₂|) * Real.log T := by
          rw [h1, h2]; gcongr
      _ = K * Real.log T := by dsimp [K]; ring
  have hmain_diff :
      ‖((T / (4 * Real.pi) * (L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) : ℝ) : ℂ) -
        ((T / (4 * Real.pi) * (Real.log T) ^ 2 : ℝ) : ℂ)‖ ≤
        (K / (4 * Real.pi)) * T * Real.log T := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_pos (by positivity)]
    calc (T / (4 * Real.pi)) * |L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂) - (Real.log T) ^ 2|
      _ ≤ (T / (4 * Real.pi)) * (K * Real.log T) :=
        mul_le_mul_of_nonneg_left habs_poly (by positivity)
      _ = (K / (4 * Real.pi)) * T * Real.log T := by ring
  calc ‖S - ((T / (4 * Real.pi) * (Real.log T) ^ 2 : ℝ) : ℂ)‖
    _ ≤ ‖S - ((T / (4 * Real.pi) * (L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) : ℝ) : ℂ)‖ +
          ‖((T / (4 * Real.pi) * (L_T ^ 2 - 2 * (1 - γ₀) * L_T + (4 - c₂)) : ℝ) : ℂ) -
            ((T / (4 * Real.pi) * (Real.log T) ^ 2 : ℝ) : ℂ)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * C₁ * T + (K / (4 * Real.pi)) * T * Real.log T := add_le_add hbound' hmain_diff
    _ ≤ 2 * C₁ * T * Real.log T + (K / (4 * Real.pi)) * T * Real.log T :=
      add_le_add_left (le_mul_of_one_le_right (by positivity) hlogT_ge_one) _
    _ = (2 * C₁ + K / (4 * Real.pi)) * T * Real.log T := by ring

end RiemannZeta.DerivativeMoments

end PaperLib
