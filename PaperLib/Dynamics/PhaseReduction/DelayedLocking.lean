/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PhaseReduction.DelayedCharacteristic
public import PaperLib.Dynamics.PhaseReduction.DelayedSpectrum
public import PaperLib.Dynamics.PhaseReduction.PhaseLocking
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Delayed Phase-Locked Solutions and First-Fourier-Mode Reduction

This module formalizes phase-locked solutions, existence and negative-slope multiplicity,
linearized stability, and first-Fourier-mode (Kuramoto--Sakaguchi) reduction for delay-coupled
limit-cycle oscillators:

1. **Delayed phase-reduced pair, locking existence, multiplicity & linearized stability**
:
   `Dynamics.IsDelayedPhasePairSol`, `Dynamics.phaseLockedPhase`,
   `Dynamics.delayedPhaseLockResidual`, `Dynamics.isDelayedPhasePairSol_phaseLocked_iff`,
   `Dynamics.delayedPhaseLockResidual_iff_sub`, locking-tongue existence
   `Dynamics.exists_phase_lock_diff_iff`, unconditional intermediate-value existence of
   in-phase ($\psi = 0$) and anti-phase ($\psi = \pi$) collective frequencies
   (`Dynamics.exists_constPhase_freq_of_periodic`, `Dynamics.exists_inPhase_freq_of_periodic`,
   `Dynamics.exists_antiPhase_freq_of_periodic`), out-of-phase pairing symmetries
   (`Dynamics.delayedPhaseLockResidual_neg`, `Dynamics.delayedPhaseLockResidual_two_pi_sub`),
   negative-slope multiplicity (`Dynamics.exists_three_inPhase_freq_of_deriv_lt`,
   `Dynamics.exists_three_antiPhase_freq_of_deriv_lt`), first-order linearization remainder
   `Dynamics.hasDerivAt_delayedPhasePair_linearization_remainder`, and spectral stability
   equivalences (`Dynamics.isSpectrallyStableDelayedPhaseLock_iff`,
   `Dynamics.isSpectrallyStableDelayedPair_inPhase_iff`,
   `Dynamics.exists_pos_real_root_inPhase_iff`).
2. **First-Fourier-mode reduction & Kuramoto--Sakaguchi stability**
:
   `Dynamics.firstFourierCoupling`, `Dynamics.kuramotoSakaguchiCoupling`,
   `Dynamics.kuramotoSakaguchiCoupling_eq_firstFourierCoupling`,
   `Dynamics.firstFourier_phaseLock_iff`, `Dynamics.firstFourier_inPhase_iff`,
   `Dynamics.firstFourier_antiPhase_iff`, `Dynamics.firstFourier_outOfPhase_cos_eq`,
   `Dynamics.firstFourier_outOfPhase_trichotomy`, and the concrete Kuramoto--Sakaguchi
   delay-induced destabilization witness
   `Dynamics.exists_kuramotoSakaguchi_destabilization_witness`.

## Main declarations

- `Dynamics.IsDelayedPhasePairSol`, `Dynamics.phaseLockedPhase`,
  `Dynamics.delayedPhaseLockResidual`, `Dynamics.isDelayedPhasePairSol_phaseLocked_iff`,
  `Dynamics.exists_phase_lock_diff_iff`, `Dynamics.exists_constPhase_freq_of_periodic`,
  `Dynamics.exists_inPhase_freq_of_periodic`, `Dynamics.exists_antiPhase_freq_of_periodic`,
  `Dynamics.delayedPhaseLockResidual_neg`, `Dynamics.delayedPhaseLockResidual_two_pi_sub`,
  `Dynamics.exists_three_inPhase_freq_of_deriv_lt`,
  `Dynamics.exists_three_antiPhase_freq_of_deriv_lt`,
  `Dynamics.delayedPairSlopeA`, `Dynamics.delayedPairSlopeB`,
  `Dynamics.hasDerivAt_delayedPhasePair_linearization_remainder`,
  `Dynamics.isSpectrallyStableDelayedPhaseLock_iff`,
  `Dynamics.isSpectrallyStableDelayedPair_inPhase_iff`,
  `Dynamics.exists_pos_real_root_inPhase_iff`
- `Dynamics.firstFourierCoupling`, `Dynamics.kuramotoSakaguchiCoupling`,
  `Dynamics.kuramotoSakaguchiCoupling_eq_firstFourierCoupling`,
  `Dynamics.firstFourier_phaseLock_iff`, `Dynamics.firstFourier_inPhase_iff`,
  `Dynamics.firstFourier_antiPhase_iff`, `Dynamics.firstFourier_outOfPhase_cos_eq`,
  `Dynamics.firstFourier_outOfPhase_trichotomy`,
  `Dynamics.delayedPairSlopeA_kuramotoSakaguchi`,
  `Dynamics.delayedPairSlopeB_kuramotoSakaguchi`,
  `Dynamics.kuramotoSakaguchi_inPhase_stability`,
  `Dynamics.kuramotoSakaguchi_antiPhase_stability`,
  `Dynamics.exists_kuramotoSakaguchi_destabilization_witness`

## References

* Isam Al-Darabsah, Sue Ann Campbell, *A Phase Model with Large Time Delayed Coupling*,
  arXiv:1910.03435 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace Dynamics

/-! ### Delayed phase-reduced oscillator pair, locking existence, and linearized stability -/

section DelayedPhaseLocking

/-- Delayed phase-reduced oscillator pair:
$\dot{\theta}_1(t) = \omega_1 + \varepsilon H_1(\theta_2(t - \tau) - \theta_1(t))$ and
$\dot{\theta}_2(t) = \omega_2 + \varepsilon H_2(\theta_1(t - \tau) - \theta_2(t))$
for all $t \in \mathbb{R}$. -/
def IsDelayedPhasePairSol (ω₁ ω₂ ε τ : ℝ) (H₁ H₂ : ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt θ₁ (ω₁ + ε * H₁ (θ₂ (t - τ) - θ₁ t)) t ∧
    HasDerivAt θ₂ (ω₂ + ε * H₂ (θ₁ (t - τ) - θ₂ t)) t

theorem isDelayedPhasePairSol_def (ω₁ ω₂ ε τ : ℝ) (H₁ H₂ : ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ) :
    IsDelayedPhasePairSol ω₁ ω₂ ε τ H₁ H₂ θ₁ θ₂ =
      (∀ t : ℝ,
        HasDerivAt θ₁ (ω₁ + ε * H₁ (θ₂ (t - τ) - θ₁ t)) t ∧
        HasDerivAt θ₂ (ω₂ + ε * H₂ (θ₁ (t - τ) - θ₂ t)) t) :=
  rfl

@[simp, grind =]
theorem isDelayedPhasePairSol_iff (ω₁ ω₂ ε τ : ℝ) (H₁ H₂ : ℝ → ℝ) (θ₁ θ₂ : ℝ → ℝ) :
    IsDelayedPhasePairSol ω₁ ω₂ ε τ H₁ H₂ θ₁ θ₂ ↔
      ∀ t : ℝ,
        HasDerivAt θ₁ (ω₁ + ε * H₁ (θ₂ (t - τ) - θ₁ t)) t ∧
        HasDerivAt θ₂ (ω₂ + ε * H₂ (θ₁ (t - τ) - θ₂ t)) t :=
  Iff.rfl

/-- Uniformly rotating phase-locked trajectory $t \mapsto \Omega t + \psi$ with collective angular
frequency $\Omega$ and phase offset $\psi$. -/
def phaseLockedPhase (Ω ψ : ℝ) (t : ℝ) : ℝ :=
  Ω * t + ψ

theorem phaseLockedPhase_def (Ω ψ : ℝ) (t : ℝ) :
    phaseLockedPhase Ω ψ t = Ω * t + ψ :=
  rfl

@[simp, grind =]
theorem phaseLockedPhase_apply (Ω ψ : ℝ) (t : ℝ) :
    phaseLockedPhase Ω ψ t = Ω * t + ψ :=
  rfl

theorem hasDerivAt_phaseLockedPhase (Ω ψ t : ℝ) :
    HasDerivAt (phaseLockedPhase Ω ψ) Ω t := by
  have h : HasDerivAt (fun x : ℝ ↦ Ω * x + ψ) (Ω * 1) t :=
    ((hasDerivAt_id t).const_mul Ω).add_const ψ
  rw [mul_one] at h
  exact h

/-- Phase-locking algebraic system for collective frequency $\Omega$ and phase lag
$\psi = \psi_2 - \psi_1$:
$\Omega = \omega_1 + \varepsilon H_1(\psi - \Omega\tau)$ and
$\Omega = \omega_2 + \varepsilon H_2(-\psi - \Omega\tau)$. -/
def delayedPhaseLockResidual (ω₁ ω₂ ε τ : ℝ) (H₁ H₂ : ℝ → ℝ) (Ω ψ : ℝ) : Prop :=
  Ω = ω₁ + ε * H₁ (ψ - Ω * τ) ∧ Ω = ω₂ + ε * H₂ (-ψ - Ω * τ)

theorem delayedPhaseLockResidual_def (ω₁ ω₂ ε τ : ℝ) (H₁ H₂ : ℝ → ℝ) (Ω ψ : ℝ) :
    delayedPhaseLockResidual ω₁ ω₂ ε τ H₁ H₂ Ω ψ =
      (Ω = ω₁ + ε * H₁ (ψ - Ω * τ) ∧ Ω = ω₂ + ε * H₂ (-ψ - Ω * τ)) :=
  rfl

@[simp, grind =]
theorem delayedPhaseLockResidual_iff (ω₁ ω₂ ε τ : ℝ) (H₁ H₂ : ℝ → ℝ) (Ω ψ : ℝ) :
    delayedPhaseLockResidual ω₁ ω₂ ε τ H₁ H₂ Ω ψ ↔
      Ω = ω₁ + ε * H₁ (ψ - Ω * τ) ∧ Ω = ω₂ + ε * H₂ (-ψ - Ω * τ) :=
  Iff.rfl

/-- A uniformly rotating pair $\theta_j(t) = \Omega t + \psi_j$ ($j = 1, 2$) solves the delayed
phase-reduced system if and only if $(\Omega, \psi_2 - \psi_1)$ solves the phase-locking
equations. -/
theorem isDelayedPhasePairSol_phaseLocked_iff (ω₁ ω₂ ε τ : ℝ) (H₁ H₂ : ℝ → ℝ)
    (Ω ψ₁ ψ₂ : ℝ) :
    IsDelayedPhasePairSol ω₁ ω₂ ε τ H₁ H₂
      (phaseLockedPhase Ω ψ₁) (phaseLockedPhase Ω ψ₂) ↔
      delayedPhaseLockResidual ω₁ ω₂ ε τ H₁ H₂ Ω (ψ₂ - ψ₁) := by
  rw [isDelayedPhasePairSol_iff, delayedPhaseLockResidual_iff]
  have harg1 : ∀ t : ℝ,
      phaseLockedPhase Ω ψ₂ (t - τ) - phaseLockedPhase Ω ψ₁ t = (ψ₂ - ψ₁) - Ω * τ := fun t ↦ by
    simp only [phaseLockedPhase_apply]
    ring
  have harg2 : ∀ t : ℝ,
      phaseLockedPhase Ω ψ₁ (t - τ) - phaseLockedPhase Ω ψ₂ t = -(ψ₂ - ψ₁) - Ω * τ := fun t ↦ by
    simp only [phaseLockedPhase_apply]
    ring
  simp_rw [harg1, harg2]
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := h 0
    exact ⟨(hasDerivAt_phaseLockedPhase Ω ψ₁ 0).unique h1,
      (hasDerivAt_phaseLockedPhase Ω ψ₂ 0).unique h2⟩
  · rintro ⟨h1, h2⟩ t
    exact ⟨h1 ▸ hasDerivAt_phaseLockedPhase Ω ψ₁ t, h2 ▸ hasDerivAt_phaseLockedPhase Ω ψ₂ t⟩

/-- Difference form of the phase-locking equations:
$\omega_1 - \omega_2 = \varepsilon(H_2(-\psi - \Omega\tau) - H_1(\psi - \Omega\tau))$ together
with $\Omega = \omega_1 + \varepsilon H_1(\psi - \Omega\tau)$. -/
theorem delayedPhaseLockResidual_iff_sub (ω₁ ω₂ ε τ : ℝ) (H₁ H₂ : ℝ → ℝ) (Ω ψ : ℝ) :
    delayedPhaseLockResidual ω₁ ω₂ ε τ H₁ H₂ Ω ψ ↔
      ω₁ - ω₂ = ε * (H₂ (-ψ - Ω * τ) - H₁ (ψ - Ω * τ)) ∧
        Ω = ω₁ + ε * H₁ (ψ - Ω * τ) := by
  rw [delayedPhaseLockResidual_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    linarith
  · rintro ⟨hsub, h1⟩
    refine ⟨h1, ?_⟩
    linarith

/-- Locking-tongue existence for fixed effective delay phase $\alpha = \Omega\tau$: for continuous
$H_1, H_2$ and $\varepsilon \neq 0$, there exists $\psi \in [0, 2\pi]$ solving
$\omega_1 - \omega_2 = \varepsilon(H_2(-\psi - \alpha) - H_1(\psi - \alpha))$ if and only if
$(\omega_1 - \omega_2)/\varepsilon$ lies between the infimum and supremum of
$\psi \mapsto H_2(-\psi - \alpha) - H_1(\psi - \alpha)$ on $[0, 2\pi]$. -/
theorem exists_phase_lock_diff_iff {ω₁ ω₂ ε α : ℝ} {H₁ H₂ : ℝ → ℝ}
    (hH₁ : Continuous H₁) (hH₂ : Continuous H₂) (hε : ε ≠ 0) :
    (∃ ψ ∈ Set.Icc 0 (2 * Real.pi),
      ω₁ - ω₂ = ε * (H₂ (-ψ - α) - H₁ (ψ - α))) ↔
      (ω₁ - ω₂) / ε ∈
        Set.Icc
          (sInf ((fun ψ ↦ H₂ (-ψ - α) - H₁ (ψ - α)) '' Set.Icc 0 (2 * Real.pi)))
          (sSup ((fun ψ ↦ H₂ (-ψ - α) - H₁ (ψ - α)) '' Set.Icc 0 (2 * Real.pi))) := by
  let Γ : ℝ → ℝ := fun ψ ↦ H₂ (-ψ - α) - H₁ (ψ - α)
  have hΓ : Continuous Γ :=
    (hH₂.comp (continuous_neg.sub continuous_const)).sub
      (hH₁.comp (continuous_id.sub continuous_const))
  have hiff := exists_isPhaseLocked_Icc_two_pi_iff (Δ := -((ω₁ - ω₂) / ε)) hΓ.continuousOn
  rw [neg_neg] at hiff
  refine Iff.trans ?_ hiff
  refine exists_congr fun ψ ↦ and_congr_right fun _ ↦ ?_
  rw [isPhaseLocked_iff, neg_add_eq_zero, eq_comm, div_eq_iff hε]
  change ε * Γ ψ = ω₁ - ω₂ ↔ ω₁ - ω₂ = Γ ψ * ε
  rw [eq_comm, mul_comm]

private theorem exists_bound_of_continuous_periodic {H : ℝ → ℝ}
    (hH_cont : Continuous H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, |H x| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) (2 * Real.pi)) hH_cont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  let k : ℤ := ⌊x / (2 * Real.pi)⌋
  have hk_lo : (k : ℝ) * (2 * Real.pi) ≤ x :=
    (le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (x / (2 * Real.pi)))
  have hk_hi : x < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (x / (2 * Real.pi)))
  have hy_mem : x - (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    ⟨by linarith, by linarith⟩
  have hy_eq : H (x - (k : ℝ) * (2 * Real.pi)) = H x := by
    simpa [zsmul_eq_mul] using hH_per.sub_zsmul_eq k
  rw [← hy_eq]
  exact (hM _ hy_mem).trans (le_max_left M 0)

/-- Unconditional intermediate-value existence of a fixed-lag collective frequency $\Omega$
solving $\Omega = \omega_0 + \varepsilon H(c - \Omega \tau)$ for any continuous
$2\pi$-periodic interaction function $H$. -/
theorem exists_constPhase_freq_of_periodic (ω₀ ε τ c : ℝ) {H : ℝ → ℝ}
    (hH_cont : Continuous H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ Ω : ℝ, Ω = ω₀ + ε * H (c - Ω * τ) := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_periodic hH_cont hH_per
  let g : ℝ → ℝ := fun Ω ↦ ω₀ + ε * H (c - Ω * τ)
  have hg : Continuous g := continuous_const.add
    (continuous_const.mul
      (hH_cont.comp (continuous_const.sub (continuous_id.mul continuous_const))))
  let B := |ω₀| + |ε| * M
  have hB : 0 ≤ B := by positivity
  have hbdd : ∀ Ω : ℝ, |g Ω| ≤ B := fun Ω ↦ by
    calc
      |ω₀ + ε * H (c - Ω * τ)|
        ≤ |ω₀| + |ε * H (c - Ω * τ)| := abs_add_le _ _
      _ = |ω₀| + |ε| * |H (c - Ω * τ)| := by rw [abs_mul]
      _ ≤ |ω₀| + |ε| * M := by gcongr; exact hM (c - Ω * τ)
  let f : ℝ → ℝ := fun Ω ↦ Ω - g Ω
  have hf_lo : f (-B) ≤ 0 := by
    have h1 := (abs_le.mp (hbdd (-B))).1
    dsimp [f]
    linarith
  have hf_hi : 0 ≤ f B := by
    have h2 := (abs_le.mp (hbdd B)).2
    dsimp [f]
    linarith
  obtain ⟨Ω, _, hΩ⟩ := intermediate_value_Icc (by linarith : -B ≤ B)
    (continuous_id.sub hg).continuousOn ⟨hf_lo, hf_hi⟩
  exact ⟨Ω, sub_eq_zero.mp hΩ⟩

/-- Unconditional intermediate-value existence of an in-phase ($\psi = 0$) collective frequency
$\Omega$ for identical oscillators with any continuous $2\pi$-periodic interaction function $H$.
-/
theorem exists_inPhase_freq_of_periodic (ω₀ ε τ : ℝ) {H : ℝ → ℝ}
    (hH_cont : Continuous H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ Ω : ℝ, delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω 0 := by
  obtain ⟨Ω, hΩ⟩ := exists_constPhase_freq_of_periodic ω₀ ε τ 0 hH_cont hH_per
  refine ⟨Ω, ?_⟩
  simp only [delayedPhaseLockResidual_iff, zero_sub, neg_zero]
  rw [zero_sub] at hΩ
  exact ⟨hΩ, hΩ⟩

/-- Unconditional intermediate-value existence of an anti-phase ($\psi = \pi$) collective frequency
$\Omega$ for identical oscillators with any continuous $2\pi$-periodic interaction function $H$.
-/
theorem exists_antiPhase_freq_of_periodic (ω₀ ε τ : ℝ) {H : ℝ → ℝ}
    (hH_cont : Continuous H) (hH_per : Function.Periodic H (2 * Real.pi)) :
    ∃ Ω : ℝ, delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω Real.pi := by
  obtain ⟨Ω, hΩ⟩ := exists_constPhase_freq_of_periodic ω₀ ε τ Real.pi hH_cont hH_per
  refine ⟨Ω, ?_⟩
  have hper_pi : H (-Real.pi - Ω * τ) = H (Real.pi - Ω * τ) := by
    have hadd : -Real.pi - Ω * τ + 2 * Real.pi = Real.pi - Ω * τ := by ring
    have hper := hH_per (-Real.pi - Ω * τ)
    rw [hadd] at hper
    exact hper.symm
  rw [delayedPhaseLockResidual_iff, hper_pi]
  exact ⟨hΩ, hΩ⟩

/-- Phase-negation pairing symmetry $\psi \mapsto -\psi$ for identical coupled oscillators. -/
theorem delayedPhaseLockResidual_neg (ω₀ ε τ : ℝ) (H : ℝ → ℝ) (Ω ψ : ℝ) :
    delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω (-ψ) ↔
      delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω ψ := by
  simp only [delayedPhaseLockResidual_iff, neg_neg]
  exact and_comm

/-- Reflection pairing symmetry $\psi \mapsto 2\pi - \psi$ for identical coupled oscillators with
$2\pi$-periodic interaction function $H$. -/
theorem delayedPhaseLockResidual_two_pi_sub (ω₀ ε τ : ℝ) {H : ℝ → ℝ}
    (hH : Function.Periodic H (2 * Real.pi)) (Ω ψ : ℝ) :
    delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω (2 * Real.pi - ψ) ↔
      delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω ψ := by
  have h1 : H (2 * Real.pi - ψ - Ω * τ) = H (-ψ - Ω * τ) := by
    have heq : 2 * Real.pi - ψ - Ω * τ = (-ψ - Ω * τ) + 2 * Real.pi := by ring
    rw [heq, hH (-ψ - Ω * τ)]
  have h2 : H (-(2 * Real.pi - ψ) - Ω * τ) = H (ψ - Ω * τ) := by
    have heq : -(2 * Real.pi - ψ) - Ω * τ + 2 * Real.pi = ψ - Ω * τ := by ring
    have hper := hH (-(2 * Real.pi - ψ) - Ω * τ)
    rw [heq] at hper
    exact hper.symm
  simp only [delayedPhaseLockResidual_iff, h1, h2]
  exact and_comm

/-- Reflection $\psi \mapsto 2\pi - \psi$ maps $(0, \pi)$ into $(\pi, 2\pi)$. -/
theorem two_pi_sub_mem_Ioo_pi_two_pi {ψ : ℝ} (h0 : 0 < ψ) (hpi : ψ < Real.pi) :
    Real.pi < 2 * Real.pi - ψ ∧ 2 * Real.pi - ψ < 2 * Real.pi :=
  ⟨by linarith, by linarith⟩

private theorem exists_three_constPhase_freq_of_deriv_lt {ω₀ ε τ c Ω₀ : ℝ} {H : ℝ → ℝ}
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hroot : Ω₀ = ω₀ + ε * H (c - Ω₀ * τ))
    (hderiv : 1 + ε * τ * deriv H (c - Ω₀ * τ) < 0) :
    ∃ Ω₁ Ω₂ : ℝ, Ω₁ < Ω₀ ∧ Ω₀ < Ω₂ ∧
      Ω₁ = ω₀ + ε * H (c - Ω₁ * τ) ∧ Ω₂ = ω₀ + ε * H (c - Ω₂ * τ) := by
  have hH_cont : Continuous H := hH_c1.continuous
  obtain ⟨M, _, hM⟩ := exists_bound_of_continuous_periodic hH_cont hH_per
  let g : ℝ → ℝ := fun Ω ↦ ω₀ + ε * H (c - Ω * τ)
  have hg : Continuous g := continuous_const.add
    (continuous_const.mul
      (hH_cont.comp (continuous_const.sub (continuous_id.mul continuous_const))))
  let B := |ω₀| + |ε| * M
  have hbdd : ∀ Ω : ℝ, |g Ω| ≤ B := fun Ω ↦ by
    calc
      |ω₀ + ε * H (c - Ω * τ)|
        ≤ |ω₀| + |ε * H (c - Ω * τ)| := abs_add_le _ _
      _ = |ω₀| + |ε| * |H (c - Ω * τ)| := by rw [abs_mul]
      _ ≤ |ω₀| + |ε| * M := by gcongr; exact hM (c - Ω * τ)
  let f : ℝ → ℝ := fun Ω ↦ Ω - g Ω
  have hf : Continuous f := continuous_id.sub hg
  have hf0 : f Ω₀ = 0 := sub_eq_zero.mpr hroot
  have hg_deriv : HasDerivAt f (1 + ε * τ * deriv H (c - Ω₀ * τ)) Ω₀ := by
    have harg : HasDerivAt (fun Ω : ℝ ↦ c - Ω * τ) (-τ) Ω₀ := by
      simpa using ((hasDerivAt_id Ω₀).mul_const τ).const_sub c
    have hH_at : HasDerivAt H (deriv H (c - Ω₀ * τ)) (c - Ω₀ * τ) :=
      ((hH_c1.differentiable one_ne_zero) (c - Ω₀ * τ)).hasDerivAt
    have hg_at : HasDerivAt g (ε * (deriv H (c - Ω₀ * τ) * (-τ))) Ω₀ :=
      (hH_at.comp Ω₀ harg).const_mul ε |>.const_add ω₀
    exact ((hasDerivAt_id Ω₀).sub hg_at).congr_deriv (by ring)
  have hslope : Tendsto (fun h : ℝ ↦ (f (Ω₀ + h) - f Ω₀) / h) (𝓝[≠] 0)
      (𝓝 (1 + ε * τ * deriv H (c - Ω₀ * τ))) := by
    simpa [f, div_eq_inv_mul] using hg_deriv.tendsto_slope_zero
  have hpos_branch : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ f (Ω₀ + h) < 0 := by
    have h1 : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := eventually_nhdsWithin_of_forall fun _ hx ↦ hx
    have h2 : ∀ᶠ h in 𝓝[>] (0 : ℝ), (f (Ω₀ + h) - f Ω₀) / h < 0 :=
      (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).eventually
        (gt_mem_nhds hderiv)
    filter_upwards [h1, h2] with h hh hq
    refine ⟨hh, ?_⟩
    rw [hf0, sub_zero, div_neg_iff] at hq
    rcases hq with ⟨_, hneg⟩ | ⟨hf_neg, _⟩
    · exact absurd hh hneg.not_gt
    · exact hf_neg
  have hneg_branch : ∀ᶠ h in 𝓝[<] (0 : ℝ), h < 0 ∧ 0 < f (Ω₀ + h) := by
    have h1 : ∀ᶠ h in 𝓝[<] (0 : ℝ), h < 0 := eventually_nhdsWithin_of_forall fun _ hx ↦ hx
    have h2 : ∀ᶠ h in 𝓝[<] (0 : ℝ), (f (Ω₀ + h) - f Ω₀) / h < 0 :=
      (hslope.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_lt hx)).eventually
        (gt_mem_nhds hderiv)
    filter_upwards [h1, h2] with h hh hq
    refine ⟨hh, ?_⟩
    rw [hf0, sub_zero, div_neg_iff] at hq
    rcases hq with ⟨hf_pos, _⟩ | ⟨_, hpos⟩
    · exact hf_pos
    · exact absurd hh (lt_asymm hpos)
  obtain ⟨hp, _, hfp⟩ := hpos_branch.exists
  obtain ⟨hm, _, hfm⟩ := hneg_branch.exists
  let Ωp := Ω₀ + hp
  let Ωm := Ω₀ + hm
  let R₁ := min (Ωm - 1) (-B - 1)
  let R₂ := max (Ωp + 1) (B + 1)
  have hR₁_lt : R₁ < Ωm := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hfR₁ : f R₁ < 0 := by
    have h1 : R₁ ≤ -B - 1 := min_le_right _ _
    have h2 := (abs_le.mp (hbdd R₁)).1
    dsimp [f]
    linarith
  have hΩp_lt : Ωp < R₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hfR₂ : 0 < f R₂ := by
    have h1 : B + 1 ≤ R₂ := le_max_right _ _
    have h2 := (abs_le.mp (hbdd R₂)).2
    dsimp [f]
    linarith
  obtain ⟨Ω₁, hΩ₁_mem, hfΩ₁⟩ := intermediate_value_Icc hR₁_lt.le hf.continuousOn ⟨hfR₁.le, hfm.le⟩
  obtain ⟨Ω₂, hΩ₂_mem, hfΩ₂⟩ := intermediate_value_Icc hΩp_lt.le hf.continuousOn ⟨hfp.le, hfR₂.le⟩
  refine ⟨Ω₁, Ω₂, ?_, ?_, sub_eq_zero.mp hfΩ₁, sub_eq_zero.mp hfΩ₂⟩
  · exact lt_of_le_of_lt hΩ₁_mem.2 (by dsimp [Ωm]; linarith)
  · exact lt_of_lt_of_le (by dsimp [Ωp]; linarith) hΩ₂_mem.1

/-- Negative-slope multiplicity for in-phase states ($\psi = 0$): if $H$ is $C^1$ and
$2\pi$-periodic and at some in-phase root $\overline{\Omega}$ the frequency-map derivative satisfies
$1 + \varepsilon\tau H'(-\overline{\Omega}\tau) < 0$, then there exist at least three distinct
in-phase collective frequencies $\Omega_1 < \overline{\Omega} < \Omega_2$. -/
theorem exists_three_inPhase_freq_of_deriv_lt {ω₀ ε τ Ω₀ : ℝ} {H : ℝ → ℝ}
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hroot : delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω₀ 0)
    (hderiv : 1 + ε * τ * deriv H (-Ω₀ * τ) < 0) :
    ∃ Ω₁ Ω₂ : ℝ, Ω₁ < Ω₀ ∧ Ω₀ < Ω₂ ∧
      delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω₁ 0 ∧
      delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω₂ 0 := by
  simp only [delayedPhaseLockResidual_iff, zero_sub, neg_zero] at hroot ⊢
  have hroot1 : Ω₀ = ω₀ + ε * H (0 - Ω₀ * τ) := by simpa [zero_sub] using hroot.1
  have hderiv' : 1 + ε * τ * deriv H (0 - Ω₀ * τ) < 0 := by simpa [zero_sub] using hderiv
  obtain ⟨Ω₁, Ω₂, hlt₁, hlt₂, h₁, h₂⟩ :=
    exists_three_constPhase_freq_of_deriv_lt hH_c1 hH_per hroot1 hderiv'
  rw [zero_sub] at h₁ h₂
  exact ⟨Ω₁, Ω₂, hlt₁, hlt₂, ⟨h₁, h₁⟩, ⟨h₂, h₂⟩⟩

/-- Negative-slope multiplicity for anti-phase states ($\psi = \pi$): if $H$ is $C^1$ and
$2\pi$-periodic and at some anti-phase root $\overline{\Omega}$ the frequency-map derivative
satisfies $1 + \varepsilon\tau H'(\pi - \overline{\Omega}\tau) < 0$, then there exist at least
three distinct anti-phase collective frequencies $\Omega_1 < \overline{\Omega} < \Omega_2$. -/
theorem exists_three_antiPhase_freq_of_deriv_lt {ω₀ ε τ Ω₀ : ℝ} {H : ℝ → ℝ}
    (hH_c1 : ContDiff ℝ 1 H) (hH_per : Function.Periodic H (2 * Real.pi))
    (hroot : delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω₀ Real.pi)
    (hderiv : 1 + ε * τ * deriv H (Real.pi - Ω₀ * τ) < 0) :
    ∃ Ω₁ Ω₂ : ℝ, Ω₁ < Ω₀ ∧ Ω₀ < Ω₂ ∧
      delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω₁ Real.pi ∧
      delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω₂ Real.pi := by
  rw [delayedPhaseLockResidual_iff] at hroot
  obtain ⟨Ω₁, Ω₂, hlt₁, hlt₂, h₁, h₂⟩ :=
    exists_three_constPhase_freq_of_deriv_lt hH_c1 hH_per hroot.1 hderiv
  have hper_pi : ∀ Ω : ℝ, H (-Real.pi - Ω * τ) = H (Real.pi - Ω * τ) := fun Ω ↦ by
    have hadd : -Real.pi - Ω * τ + 2 * Real.pi = Real.pi - Ω * τ := by ring
    have hper := hH_per (-Real.pi - Ω * τ)
    rw [hadd] at hper
    exact hper.symm
  refine ⟨Ω₁, Ω₂, hlt₁, hlt₂, ?_, ?_⟩
  · rw [delayedPhaseLockResidual_iff, hper_pi Ω₁]
    exact ⟨h₁, h₁⟩
  · rw [delayedPhaseLockResidual_iff, hper_pi Ω₂]
    exact ⟨h₂, h₂⟩

/-- First effective coupling slope $a = \varepsilon H_1'(\psi - \Omega\tau)$ at a phase-locked state
$(\Omega, \psi)$. -/
noncomputable def delayedPairSlopeA (ε τ : ℝ) (H₁ : ℝ → ℝ) (Ω ψ : ℝ) : ℝ :=
  ε * deriv H₁ (ψ - Ω * τ)

theorem delayedPairSlopeA_def (ε τ : ℝ) (H₁ : ℝ → ℝ) (Ω ψ : ℝ) :
    delayedPairSlopeA ε τ H₁ Ω ψ = ε * deriv H₁ (ψ - Ω * τ) :=
  rfl

@[simp, grind =]
theorem delayedPairSlopeA_apply (ε τ : ℝ) (H₁ : ℝ → ℝ) (Ω ψ : ℝ) :
    delayedPairSlopeA ε τ H₁ Ω ψ = ε * deriv H₁ (ψ - Ω * τ) :=
  rfl

/-- Second effective coupling slope $b = \varepsilon H_2'(-\psi - \Omega\tau)$ at a phase-locked
state $(\Omega, \psi)$. -/
noncomputable def delayedPairSlopeB (ε τ : ℝ) (H₂ : ℝ → ℝ) (Ω ψ : ℝ) : ℝ :=
  ε * deriv H₂ (-ψ - Ω * τ)

theorem delayedPairSlopeB_def (ε τ : ℝ) (H₂ : ℝ → ℝ) (Ω ψ : ℝ) :
    delayedPairSlopeB ε τ H₂ Ω ψ = ε * deriv H₂ (-ψ - Ω * τ) :=
  rfl

@[simp, grind =]
theorem delayedPairSlopeB_apply (ε τ : ℝ) (H₂ : ℝ → ℝ) (Ω ψ : ℝ) :
    delayedPairSlopeB ε τ H₂ Ω ψ = ε * deriv H₂ (-ψ - Ω * τ) :=
  rfl

private theorem isLittleO_sub_of_differentiableAt {ε Ω ω x₀ : ℝ} {H : ℝ → ℝ}
    (hlock : Ω = ω + ε * H x₀) (hH : DifferentiableAt ℝ H x₀) :
    (fun w : ℝ × ℝ ↦
      (ω + ε * H (x₀ + (w.2 - w.1))) -
      (Ω - (ε * deriv H x₀) * w.1 + (ε * deriv H x₀) * w.2)) =o[𝓝 (0 : ℝ × ℝ)] id := by
  have hshift : Tendsto (fun h : ℝ ↦ x₀ + h) (𝓝 0) (𝓝 x₀) := by
    simpa using (continuous_const_add x₀).tendsto 0
  have h1 : (fun h : ℝ ↦ H (x₀ + h) - H x₀ - h * deriv H x₀) =o[𝓝 0] id := by
    have h0 := hH.hasDerivAt.isLittleO.comp_tendsto hshift
    refine h0.congr' (Eventually.of_forall fun h ↦ ?_) (Eventually.of_forall fun h ↦ ?_)
    · simp [smul_eq_mul]
    · simp
  let L : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hL_tendsto : Tendsto L (𝓝 (0 : ℝ × ℝ)) (𝓝 0) := by
    simpa using L.continuous.tendsto (0 : ℝ × ℝ)
  have h2 := (h1.comp_tendsto hL_tendsto).trans_isBigO (L.isBigO_id (𝓝 (0 : ℝ × ℝ)))
  have h3 := h2.const_mul_left ε
  refine h3.congr' (Eventually.of_forall fun w ↦ ?_) EventuallyEq.rfl
  simp only [Function.comp_apply, L, sub_apply, ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.coe_fst']
  rw [hlock]
  ring

/-- First-order linearization remainder bound around a phase-locked trajectory
$\theta_j(t) = \Omega t + \psi_j + u_j(t)$: the difference between the nonlinear right-hand side
and $\Omega - a u_1(t) + a u_2(t - \tau)$ (resp. $\Omega - b u_2(t) + b u_1(t - \tau)$) is
$o(\|(u_1(t), u_2(t - \tau))\|)$ as $(u_1(t), u_2(t - \tau)) \to (0, 0)$. -/
theorem hasDerivAt_delayedPhasePair_linearization_remainder
    {ω₁ ω₂ ε τ : ℝ} {H₁ H₂ : ℝ → ℝ} {Ω ψ₁ ψ₂ : ℝ}
    (hlock : delayedPhaseLockResidual ω₁ ω₂ ε τ H₁ H₂ Ω (ψ₂ - ψ₁))
    (hH₁ : DifferentiableAt ℝ H₁ ((ψ₂ - ψ₁) - Ω * τ))
    (hH₂ : DifferentiableAt ℝ H₂ (-(ψ₂ - ψ₁) - Ω * τ)) (t : ℝ) :
    (fun w : ℝ × ℝ ↦
      (ω₁ + ε * H₁ ((phaseLockedPhase Ω ψ₂ (t - τ) + w.2) -
        (phaseLockedPhase Ω ψ₁ t + w.1))) -
      (Ω - delayedPairSlopeA ε τ H₁ Ω (ψ₂ - ψ₁) * w.1 +
        delayedPairSlopeA ε τ H₁ Ω (ψ₂ - ψ₁) * w.2)) =o[𝓝 (0 : ℝ × ℝ)] id ∧
    (fun w : ℝ × ℝ ↦
      (ω₂ + ε * H₂ ((phaseLockedPhase Ω ψ₁ (t - τ) + w.1) -
        (phaseLockedPhase Ω ψ₂ t + w.2))) -
      (Ω - delayedPairSlopeB ε τ H₂ Ω (ψ₂ - ψ₁) * w.2 +
        delayedPairSlopeB ε τ H₂ Ω (ψ₂ - ψ₁) * w.1)) =o[𝓝 (0 : ℝ × ℝ)] id := by
  rw [delayedPhaseLockResidual_iff] at hlock
  refine ⟨?_, ?_⟩
  · have hsub1 := isLittleO_sub_of_differentiableAt hlock.1 hH₁
    refine hsub1.congr' (Eventually.of_forall fun w ↦ ?_) EventuallyEq.rfl
    have harg : (phaseLockedPhase Ω ψ₂ (t - τ) + w.2) - (phaseLockedPhase Ω ψ₁ t + w.1) =
        (ψ₂ - ψ₁) - Ω * τ + (w.2 - w.1) := by
      simp only [phaseLockedPhase_apply]
      ring
    simp only [harg, delayedPairSlopeA_apply]
  · have hsub2 := isLittleO_sub_of_differentiableAt hlock.2 hH₂
    have hswap : Tendsto (fun w : ℝ × ℝ ↦ (w.2, w.1)) (𝓝 (0 : ℝ × ℝ)) (𝓝 (0 : ℝ × ℝ)) :=
      (continuous_snd.prodMk continuous_fst).tendsto (0 : ℝ × ℝ)
    have hswap_bigO : (fun w : ℝ × ℝ ↦ (w.2, w.1)) =O[𝓝 (0 : ℝ × ℝ)] id :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ |>.prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).isBigO_id
        (𝓝 (0 : ℝ × ℝ))
    have hsub2' := (hsub2.comp_tendsto hswap).trans_isBigO hswap_bigO
    refine hsub2'.congr' (Eventually.of_forall fun w ↦ ?_) EventuallyEq.rfl
    have harg : (phaseLockedPhase Ω ψ₁ (t - τ) + w.1) - (phaseLockedPhase Ω ψ₂ t + w.2) =
        -(ψ₂ - ψ₁) - Ω * τ + (w.1 - w.2) := by
      simp only [phaseLockedPhase_apply]
      ring
    simp only [Function.comp_apply, harg, delayedPairSlopeB_apply]

/-- Spectral stability characterization of a phase-locked state $(\Omega, \psi)$ for $\tau > 0$
in terms of the effective coupling slopes $a = \varepsilon H_1'(\psi - \Omega\tau)$ and
$b = \varepsilon H_2'(-\psi - \Omega\tau)$. -/
theorem isSpectrallyStableDelayedPhaseLock_iff {ε τ : ℝ} (hτ : 0 < τ)
    (H₁ H₂ : ℝ → ℝ) (Ω ψ : ℝ) :
    IsSpectrallyStableDelayedPair
        (delayedPairSlopeA ε τ H₁ Ω ψ) (delayedPairSlopeB ε τ H₂ Ω ψ) τ ↔
      0 < delayedPairSlopeA ε τ H₁ Ω ψ + delayedPairSlopeB ε τ H₂ Ω ψ ∧
        0 < delayedPairSlopeA ε τ H₁ Ω ψ + delayedPairSlopeB ε τ H₂ Ω ψ +
          2 * τ * delayedPairSlopeA ε τ H₁ Ω ψ * delayedPairSlopeB ε τ H₂ Ω ψ :=
  isSpectrallyStableDelayedPair_iff_of_pos hτ

/-- For identical oscillators at the in-phase state $\psi = 0$ with delay $\tau > 0$, spectral
stability holds if and only if $\varepsilon H'(-\Omega\tau) > 0$. -/
theorem isSpectrallyStableDelayedPair_inPhase_iff {ε τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (Ω : ℝ) :
    IsSpectrallyStableDelayedPair
        (delayedPairSlopeA ε τ H Ω 0) (delayedPairSlopeB ε τ H Ω 0) τ ↔
      0 < ε * deriv H (-Ω * τ) := by
  have ha : delayedPairSlopeA ε τ H Ω 0 = ε * deriv H (-Ω * τ) := by
    simp [delayedPairSlopeA_apply]
  have hb : delayedPairSlopeB ε τ H Ω 0 = ε * deriv H (-Ω * τ) := by
    simp [delayedPairSlopeB_apply]
  rw [ha, hb, isSpectrallyStableDelayedPair_iff_of_pos hτ]
  set a := ε * deriv H (-Ω * τ)
  constructor
  · rintro ⟨h1, _⟩
    linarith
  · intro ha_pos
    refine ⟨by linarith, ?_⟩
    have hsq : 0 < 2 * τ * a * a := by positivity
    linarith

/-- For identical oscillators at the in-phase state $\psi = 0$ with delay $\tau > 0$, a strictly
positive real characteristic root exists if and only if $\varepsilon H'(-\Omega\tau) < 0$. -/
theorem exists_pos_real_root_inPhase_iff {ε τ : ℝ} (hτ : 0 < τ)
    (H : ℝ → ℝ) (Ω : ℝ) :
    (∃ x : ℝ, 0 < x ∧
      delayedPairCharQuasipoly
        (delayedPairSlopeA ε τ H Ω 0) (delayedPairSlopeB ε τ H Ω 0) τ (x : ℂ) = 0) ↔
      ε * deriv H (-Ω * τ) < 0 := by
  have ha : delayedPairSlopeA ε τ H Ω 0 = ε * deriv H (-Ω * τ) := by
    simp [delayedPairSlopeA_apply]
  have hb : delayedPairSlopeB ε τ H Ω 0 = ε * deriv H (-Ω * τ) := by
    simp [delayedPairSlopeB_apply]
  rw [ha, hb, exists_pos_real_root_iff hτ]
  set a := ε * deriv H (-Ω * τ)
  constructor
  · rintro (h1 | h2)
    · linarith
    · by_contra! ha_nonneg
      have hsq : 0 ≤ 2 * τ * a * a := by positivity
      linarith
  · intro ha_neg
    left
    linarith

end DelayedPhaseLocking

/-! ### First-Fourier-mode reduction and Kuramoto--Sakaguchi stability -/

section FirstFourierReduction

/-- First-Fourier-mode $2\pi$-periodic phase-interaction function
$H(\phi) = a_0 + a_1 \cos\phi + b_1 \sin\phi$. -/
noncomputable def firstFourierCoupling (a₀ a₁ b₁ ϕ : ℝ) : ℝ :=
  a₀ + a₁ * Real.cos ϕ + b₁ * Real.sin ϕ

theorem firstFourierCoupling_def (a₀ a₁ b₁ ϕ : ℝ) :
    firstFourierCoupling a₀ a₁ b₁ ϕ = a₀ + a₁ * Real.cos ϕ + b₁ * Real.sin ϕ :=
  rfl

@[simp, grind =]
theorem firstFourierCoupling_apply (a₀ a₁ b₁ ϕ : ℝ) :
    firstFourierCoupling a₀ a₁ b₁ ϕ = a₀ + a₁ * Real.cos ϕ + b₁ * Real.sin ϕ :=
  rfl

theorem periodic_firstFourierCoupling (a₀ a₁ b₁ : ℝ) :
    Function.Periodic (firstFourierCoupling a₀ a₁ b₁) (2 * Real.pi) := by
  intro ϕ
  simp [firstFourierCoupling_apply, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem contDiff_firstFourierCoupling {n : WithTop ℕ∞} (a₀ a₁ b₁ : ℝ) :
    ContDiff ℝ n (firstFourierCoupling a₀ a₁ b₁) := by
  change ContDiff ℝ n (fun ϕ ↦ a₀ + a₁ * Real.cos ϕ + b₁ * Real.sin ϕ)
  exact (contDiff_const.add (contDiff_const.mul Real.contDiff_cos)).add
    (contDiff_const.mul Real.contDiff_sin)

theorem hasDerivAt_firstFourierCoupling (a₀ a₁ b₁ ϕ : ℝ) :
    HasDerivAt (firstFourierCoupling a₀ a₁ b₁) (-a₁ * Real.sin ϕ + b₁ * Real.cos ϕ) ϕ := by
  have h1 := ((Real.hasDerivAt_cos ϕ).const_mul a₁).const_add a₀
  have h2 := (Real.hasDerivAt_sin ϕ).const_mul b₁
  exact (h1.add h2).congr_deriv (by ring)

@[simp]
theorem deriv_firstFourierCoupling (a₀ a₁ b₁ ϕ : ℝ) :
    deriv (firstFourierCoupling a₀ a₁ b₁) ϕ = -a₁ * Real.sin ϕ + b₁ * Real.cos ϕ :=
  (hasDerivAt_firstFourierCoupling a₀ a₁ b₁ ϕ).deriv

/-- Kuramoto--Sakaguchi phase-interaction function $H(\phi) = K \sin(\phi - \beta)$ with coupling
strength $K$ and phase frustration $\beta$. -/
noncomputable def kuramotoSakaguchiCoupling (K β ϕ : ℝ) : ℝ :=
  K * Real.sin (ϕ - β)

theorem kuramotoSakaguchiCoupling_def (K β ϕ : ℝ) :
    kuramotoSakaguchiCoupling K β ϕ = K * Real.sin (ϕ - β) :=
  rfl

@[simp, grind =]
theorem kuramotoSakaguchiCoupling_apply (K β ϕ : ℝ) :
    kuramotoSakaguchiCoupling K β ϕ = K * Real.sin (ϕ - β) :=
  rfl

theorem periodic_kuramotoSakaguchiCoupling (K β : ℝ) :
    Function.Periodic (kuramotoSakaguchiCoupling K β) (2 * Real.pi) := by
  intro ϕ
  have hadd : ϕ + 2 * Real.pi - β = (ϕ - β) + 2 * Real.pi := by ring
  simp [kuramotoSakaguchiCoupling_apply, hadd, Real.sin_add_two_pi]

theorem contDiff_kuramotoSakaguchiCoupling {n : WithTop ℕ∞} (K β : ℝ) :
    ContDiff ℝ n (kuramotoSakaguchiCoupling K β) := by
  change ContDiff ℝ n (fun ϕ ↦ K * Real.sin (ϕ - β))
  exact contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.sub contDiff_const))

theorem hasDerivAt_kuramotoSakaguchiCoupling (K β ϕ : ℝ) :
    HasDerivAt (kuramotoSakaguchiCoupling K β) (K * Real.cos (ϕ - β)) ϕ := by
  have harg : HasDerivAt (fun x : ℝ ↦ x - β) 1 ϕ := (hasDerivAt_id ϕ).sub_const β
  have h : HasDerivAt (fun x : ℝ ↦ K * (Real.sin ∘ fun y ↦ y - β) x)
      (K * ((1 : ℝ) • Real.cos (ϕ - β))) ϕ :=
    ((Real.hasDerivAt_sin (ϕ - β)).scomp ϕ harg).const_mul K
  rw [one_smul] at h
  exact h

@[simp]
theorem deriv_kuramotoSakaguchiCoupling (K β ϕ : ℝ) :
    deriv (kuramotoSakaguchiCoupling K β) ϕ = K * Real.cos (ϕ - β) :=
  (hasDerivAt_kuramotoSakaguchiCoupling K β ϕ).deriv

/-- Expansion of Kuramoto--Sakaguchi coupling $K \sin(\phi - \beta)$ as a first-Fourier-mode
coupling with $a_0 = 0$, $a_1 = -K \sin\beta$, and $b_1 = K \cos\beta$. -/
theorem kuramotoSakaguchiCoupling_eq_firstFourierCoupling (K β ϕ : ℝ) :
    kuramotoSakaguchiCoupling K β ϕ =
      firstFourierCoupling 0 (-K * Real.sin β) (K * Real.cos β) ϕ := by
  simp only [kuramotoSakaguchiCoupling_apply, firstFourierCoupling_apply, Real.sin_sub]
  ring

private theorem firstFourier_sub_delay (a₀ a₁ b₁ ψ α : ℝ) :
    firstFourierCoupling a₀ a₁ b₁ (ψ - α) =
      a₀ + (a₁ * Real.cos α - b₁ * Real.sin α) * Real.cos ψ +
        (a₁ * Real.sin α + b₁ * Real.cos α) * Real.sin ψ := by
  simp only [firstFourierCoupling_apply, Real.cos_sub, Real.sin_sub]
  ring

private theorem firstFourier_neg_sub_delay (a₀ a₁ b₁ ψ α : ℝ) :
    firstFourierCoupling a₀ a₁ b₁ (-ψ - α) =
      a₀ + (a₁ * Real.cos α - b₁ * Real.sin α) * Real.cos ψ -
        (a₁ * Real.sin α + b₁ * Real.cos α) * Real.sin ψ := by
  have hneg : -ψ - α = -(ψ + α) := by ring
  rw [firstFourierCoupling_apply, hneg, Real.cos_neg, Real.sin_neg, Real.cos_add, Real.sin_add]
  ring

/-- Exact trigonometric reduction of the identical-oscillator phase-locking system for
`Dynamics.firstFourierCoupling a₀ a₁ b₁` when $\varepsilon \neq 0$:
$(a_1 \sin(\Omega\tau) + b_1 \cos(\Omega\tau)) \sin\psi = 0$ and
$\Omega = \omega_0 + \varepsilon(a_0 + (a_1 \cos(\Omega\tau) - b_1 \sin(\Omega\tau))\cos\psi)$.
-/
theorem firstFourier_phaseLock_iff {ω₀ ε τ a₀ a₁ b₁ Ω ψ : ℝ} (hε : ε ≠ 0) :
    delayedPhaseLockResidual ω₀ ω₀ ε τ
      (firstFourierCoupling a₀ a₁ b₁) (firstFourierCoupling a₀ a₁ b₁) Ω ψ ↔
      (a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ)) * Real.sin ψ = 0 ∧
        Ω = ω₀ + ε * (a₀ + (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ)) * Real.cos ψ) := by
  rw [delayedPhaseLockResidual_iff, firstFourier_sub_delay, firstFourier_neg_sub_delay]
  set B := a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ)
  set C := a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ)
  constructor
  · rintro ⟨h1, h2⟩
    have hdiff : 2 * ε * (C * Real.sin ψ) = 0 := by linarith
    have hCsin : C * Real.sin ψ = 0 :=
      (mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero two_ne_zero hε)
    refine ⟨hCsin, ?_⟩
    rw [hCsin, add_zero] at h1
    exact h1
  · rintro ⟨hCsin, hΩ⟩
    refine ⟨?_, ?_⟩
    · rw [hCsin, add_zero]
      exact hΩ
    · rw [hCsin, sub_zero]
      exact hΩ

/-- In-phase ($\psi = 0$) frequency equation for `Dynamics.firstFourierCoupling`. -/
theorem firstFourier_inPhase_iff (ω₀ ε τ a₀ a₁ b₁ Ω : ℝ) :
    delayedPhaseLockResidual ω₀ ω₀ ε τ
      (firstFourierCoupling a₀ a₁ b₁) (firstFourierCoupling a₀ a₁ b₁) Ω 0 ↔
      Ω = ω₀ + ε * (a₀ + (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ))) := by
  rw [delayedPhaseLockResidual_iff, firstFourier_sub_delay, firstFourier_neg_sub_delay]
  simp

/-- Anti-phase ($\psi = \pi$) frequency equation for `Dynamics.firstFourierCoupling`. -/
theorem firstFourier_antiPhase_iff (ω₀ ε τ a₀ a₁ b₁ Ω : ℝ) :
    delayedPhaseLockResidual ω₀ ω₀ ε τ
      (firstFourierCoupling a₀ a₁ b₁) (firstFourierCoupling a₀ a₁ b₁) Ω Real.pi ↔
      Ω = ω₀ + ε * (a₀ - (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ))) := by
  rw [delayedPhaseLockResidual_iff, firstFourier_sub_delay, firstFourier_neg_sub_delay]
  simp only [Real.cos_pi, Real.sin_pi, mul_zero, add_zero, sub_zero, mul_neg, mul_one,
    and_self]
  rfl

/-- Out-of-phase branch equation ($\sin\psi \neq 0$): on any out-of-phase locked state with
$\varepsilon \neq 0$ and $B(\Omega\tau) = a_1 \cos(\Omega\tau) - b_1 \sin(\Omega\tau) \neq 0$,
the delay frequency satisfies $a_1 \sin(\Omega\tau) + b_1 \cos(\Omega\tau) = 0$ and
$\cos\psi = \frac{(\Omega - \omega_0)/\varepsilon - a_0}{B(\Omega\tau)}$. -/
theorem firstFourier_outOfPhase_cos_eq {ω₀ ε τ a₀ a₁ b₁ Ω ψ : ℝ}
    (hε : ε ≠ 0) (hB : a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ) ≠ 0)
    (hsin : Real.sin ψ ≠ 0)
    (hlock : delayedPhaseLockResidual ω₀ ω₀ ε τ
      (firstFourierCoupling a₀ a₁ b₁) (firstFourierCoupling a₀ a₁ b₁) Ω ψ) :
    a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ) = 0 ∧
      Real.cos ψ =
        ((Ω - ω₀) / ε - a₀) / (a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ)) := by
  obtain ⟨hCsin, hΩ⟩ := (firstFourier_phaseLock_iff hε).mp hlock
  refine ⟨(mul_eq_zero.mp hCsin).resolve_right hsin, ?_⟩
  field_simp
  linarith

private theorem cos_eq_one_iff_of_mem_Ico {ψ : ℝ} (hψ : ψ ∈ Set.Ico 0 (2 * Real.pi)) :
    Real.cos ψ = 1 ↔ ψ = 0 := by
  constructor
  · intro hcos
    by_cases hle : ψ ≤ Real.pi
    · have harc := Real.arccos_cos hψ.1 hle
      rw [hcos, Real.arccos_one] at harc
      exact harc.symm
    · have harc := Real.arccos_cos (by linarith [hψ.2] : 0 ≤ 2 * Real.pi - ψ)
        (by linarith [not_le.mp hle])
      rw [Real.cos_two_pi_sub, hcos, Real.arccos_one] at harc
      linarith [hψ.2]
  · rintro rfl
    exact Real.cos_zero

private theorem cos_eq_neg_one_iff_of_mem_Ico {ψ : ℝ} (hψ : ψ ∈ Set.Ico 0 (2 * Real.pi)) :
    Real.cos ψ = -1 ↔ ψ = Real.pi := by
  constructor
  · intro hcos
    by_cases hle : ψ ≤ Real.pi
    · have harc := Real.arccos_cos hψ.1 hle
      rw [hcos, Real.arccos_neg_one] at harc
      exact harc.symm
    · have harc := Real.arccos_cos (by linarith [hψ.2] : 0 ≤ 2 * Real.pi - ψ)
        (by linarith [not_le.mp hle])
      rw [Real.cos_two_pi_sub, hcos, Real.arccos_neg_one] at harc
      linarith
  · rintro rfl
    exact Real.cos_pi

/-- Three-case multiplicity trichotomy for the first-Fourier-mode branch when
$a_1 \sin(\Omega\tau) + b_1 \cos(\Omega\tau) = 0$ and
$B = a_1 \cos(\Omega\tau) - b_1 \sin(\Omega\tau) \neq 0$:
setting $r = (\Omega - \omega_0)/\varepsilon - a_0$,
1. if $|r| < |B|$, there are two distinct solutions $\psi^* \in (0, \pi)$ and
   $2\pi - \psi^* \in (\pi, 2\pi)$ exhausting all solutions in $[0, 2\pi]$;
2. if $|r| = |B|$, there is a unique solution in $[0, 2\pi)$ (namely $\psi = 0$ when $r = B$ and
   $\psi = \pi$ when $r = -B$);
3. if $|B| < |r|$, no real solution $\psi$ exists. -/
theorem firstFourier_outOfPhase_trichotomy {ω₀ ε τ a₀ a₁ b₁ Ω : ℝ} (hε : ε ≠ 0)
    (hC : a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ) = 0)
    (hB : a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ) ≠ 0) :
    let B := a₁ * Real.cos (Ω * τ) - b₁ * Real.sin (Ω * τ)
    let r := (Ω - ω₀) / ε - a₀
    let H := firstFourierCoupling a₀ a₁ b₁
    (|r| < |B| →
      ∃ ψStar ∈ Set.Ioo 0 Real.pi,
        ψStar ≠ 2 * Real.pi - ψStar ∧
        (2 * Real.pi - ψStar) ∈ Set.Ioo Real.pi (2 * Real.pi) ∧
        delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω ψStar ∧
        delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω (2 * Real.pi - ψStar) ∧
        ∀ ψ ∈ Set.Icc 0 (2 * Real.pi),
          delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω ψ → ψ = ψStar ∨ ψ = 2 * Real.pi - ψStar) ∧
    (|r| = |B| →
      (∃! ψ : ℝ, ψ ∈ Set.Ico 0 (2 * Real.pi) ∧
        delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω ψ) ∧
      (r = B → delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω 0) ∧
      (r = -B → delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω Real.pi)) ∧
    (|B| < |r| → ¬ ∃ ψ : ℝ, delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω ψ) := by
  intro B r H
  have hB' : B ≠ 0 := hB
  have hcos_iff : ∀ ψ : ℝ,
      delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω ψ ↔ Real.cos ψ = r / B := by
    intro ψ
    rw [firstFourier_phaseLock_iff hε]
    change (a₁ * Real.sin (Ω * τ) + b₁ * Real.cos (Ω * τ)) * Real.sin ψ = 0 ∧
      Ω = ω₀ + ε * (a₀ + B * Real.cos ψ) ↔ Real.cos ψ = r / B
    simp only [hC, zero_mul, true_and]
    constructor
    · intro hΩ
      dsimp [r]
      rw [hΩ]
      field_simp [hB', hε]
      ring
    · intro hcos
      rw [hcos]
      dsimp [r]
      field_simp [hB', hε]
      ring
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    have habs_lt : |r / B| < 1 := by
      rw [abs_div]
      exact (div_lt_one (abs_pos.mpr hB)).mpr hlt
    obtain ⟨hc_gt, hc_lt⟩ := abs_lt.mp habs_lt
    let ψStar := Real.arccos (r / B)
    have h0_lt : 0 < ψStar := Real.arccos_pos.mpr hc_lt
    have hlt_pi : ψStar < Real.pi := Real.arccos_lt_pi.mpr hc_gt
    have hcos_star : Real.cos ψStar = r / B := Real.cos_arccos hc_gt.le hc_lt.le
    have hlock_star : delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω ψStar :=
      (hcos_iff ψStar).mpr hcos_star
    have hlock_refl : delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω (2 * Real.pi - ψStar) :=
      (delayedPhaseLockResidual_two_pi_sub ω₀ ε τ (periodic_firstFourierCoupling a₀ a₁ b₁)
        Ω ψStar).mpr hlock_star
    refine ⟨ψStar, ⟨h0_lt, hlt_pi⟩, by linarith,
      two_pi_sub_mem_Ioo_pi_two_pi h0_lt hlt_pi, hlock_star, hlock_refl, fun ψ hψ hlock ↦ ?_⟩
    have hcos_ψ : Real.cos ψ = r / B := (hcos_iff ψ).mp hlock
    by_cases hle : ψ ≤ Real.pi
    · left
      have harc := Real.arccos_cos hψ.1 hle
      rw [hcos_ψ] at harc
      exact harc.symm
    · right
      have harc := Real.arccos_cos (by linarith [hψ.2] : 0 ≤ 2 * Real.pi - ψ)
        (by linarith [not_le.mp hle])
      rw [Real.cos_two_pi_sub, hcos_ψ] at harc
      linarith
  · intro heq
    have habs_eq : |r / B| = 1 := by
      rw [abs_div, heq, div_self (abs_pos.mpr hB).ne']
    rcases abs_eq zero_le_one |>.mp habs_eq with hc1 | hcneg1
    · have h0_sol : delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω 0 :=
        (hcos_iff 0).mpr (by rw [Real.cos_zero, hc1])
      refine ⟨⟨0, ⟨⟨le_rfl, Real.two_pi_pos⟩, h0_sol⟩, fun ψ ⟨hψ, hlock⟩ ↦ ?_⟩,
        fun _ ↦ h0_sol, fun hr_neg ↦ ?_⟩
      · exact (cos_eq_one_iff_of_mem_Ico hψ).mp (((hcos_iff ψ).mp hlock).trans hc1)
      · exfalso
        have hrb : r / B = -1 := by rw [hr_neg, neg_div, div_self hB]
        rw [hrb] at hc1
        norm_num at hc1
    · have hpi_sol : delayedPhaseLockResidual ω₀ ω₀ ε τ H H Ω Real.pi :=
        (hcos_iff Real.pi).mpr (by rw [Real.cos_pi, hcneg1])
      refine ⟨⟨Real.pi, ⟨⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩, hpi_sol⟩,
        fun ψ ⟨hψ, hlock⟩ ↦ ?_⟩, fun hr_pos ↦ ?_, fun _ ↦ hpi_sol⟩
      · exact (cos_eq_neg_one_iff_of_mem_Ico hψ).mp (((hcos_iff ψ).mp hlock).trans hcneg1)
      · exfalso
        have hrb : r / B = 1 := by rw [hr_pos, div_self hB]
        rw [hrb] at hcneg1
        norm_num at hcneg1
  · intro hgt ⟨ψ, hlock⟩
    have hcos : Real.cos ψ = r / B := (hcos_iff ψ).mp hlock
    have habs_gt : 1 < |r / B| := by
      rw [abs_div]
      exact (one_lt_div (abs_pos.mpr hB)).mpr hgt
    have habs_le : |r / B| ≤ 1 := by
      rw [← hcos]
      exact Real.abs_cos_le_one ψ
    linarith

/-- Effective coupling slope $a = \varepsilon K_1 \cos(\psi - \Omega\tau - \beta_1)$ for
Kuramoto--Sakaguchi interaction `Dynamics.kuramotoSakaguchiCoupling K₁ β₁`. -/
theorem delayedPairSlopeA_kuramotoSakaguchi (ε τ K₁ β₁ Ω ψ : ℝ) :
    delayedPairSlopeA ε τ (kuramotoSakaguchiCoupling K₁ β₁) Ω ψ =
      ε * K₁ * Real.cos (ψ - Ω * τ - β₁) := by
  rw [delayedPairSlopeA_apply, deriv_kuramotoSakaguchiCoupling, mul_assoc]

/-- Effective coupling slope $b = \varepsilon K_2 \cos(-\psi - \Omega\tau - \beta_2)$ for
Kuramoto--Sakaguchi interaction `Dynamics.kuramotoSakaguchiCoupling K₂ β₂`. -/
theorem delayedPairSlopeB_kuramotoSakaguchi (ε τ K₂ β₂ Ω ψ : ℝ) :
    delayedPairSlopeB ε τ (kuramotoSakaguchiCoupling K₂ β₂) Ω ψ =
      ε * K₂ * Real.cos (-ψ - Ω * τ - β₂) := by
  rw [delayedPairSlopeB_apply, deriv_kuramotoSakaguchiCoupling, mul_assoc]

/-- Symmetric Kuramoto--Sakaguchi in-phase ($\psi = 0$) spectral stability and instability:
for $\varepsilon > 0$, $K > 0$, and $\tau > 0$, both effective slopes equal
$\varepsilon K \cos(\Omega\tau + \beta)$, so the in-phase state is spectrally stable if and only if
$\cos(\Omega\tau + \beta) > 0$, and possesses a strictly positive real characteristic root if and
only if $\cos(\Omega\tau + \beta) < 0$. -/
theorem kuramotoSakaguchi_inPhase_stability {ε τ K β Ω : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hK : 0 < K) :
    let H := kuramotoSakaguchiCoupling K β
    delayedPairSlopeA ε τ H Ω 0 = ε * K * Real.cos (Ω * τ + β) ∧
    delayedPairSlopeB ε τ H Ω 0 = ε * K * Real.cos (Ω * τ + β) ∧
    (IsSpectrallyStableDelayedPair (delayedPairSlopeA ε τ H Ω 0) (delayedPairSlopeB ε τ H Ω 0) τ ↔
      0 < Real.cos (Ω * τ + β)) ∧
    ((∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly
        (delayedPairSlopeA ε τ H Ω 0) (delayedPairSlopeB ε τ H Ω 0) τ (x : ℂ) = 0) ↔
      Real.cos (Ω * τ + β) < 0) := by
  intro H
  have hcos : Real.cos (0 - Ω * τ - β) = Real.cos (Ω * τ + β) := by
    rw [show (0 : ℝ) - Ω * τ - β = -(Ω * τ + β) by ring, Real.cos_neg]
  have hcos' : Real.cos (-0 - Ω * τ - β) = Real.cos (Ω * τ + β) := by
    rw [show -(0 : ℝ) - Ω * τ - β = -(Ω * τ + β) by ring, Real.cos_neg]
  have ha : delayedPairSlopeA ε τ H Ω 0 = ε * K * Real.cos (Ω * τ + β) := by
    rw [delayedPairSlopeA_kuramotoSakaguchi, hcos]
  have hb : delayedPairSlopeB ε τ H Ω 0 = ε * K * Real.cos (Ω * τ + β) := by
    rw [delayedPairSlopeB_kuramotoSakaguchi, hcos']
  have hderiv : ε * deriv H (-Ω * τ) = (ε * K) * Real.cos (Ω * τ + β) := by
    rw [deriv_kuramotoSakaguchiCoupling,
      show -Ω * τ - β = -(Ω * τ + β) by ring, Real.cos_neg, mul_assoc]
  have hεK : 0 < ε * K := mul_pos hε hK
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [isSpectrallyStableDelayedPair_inPhase_iff hτ H Ω, hderiv, mul_pos_iff_of_pos_left hεK]
  · rw [exists_pos_real_root_inPhase_iff hτ H Ω, hderiv]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hεK h⟩

/-- Symmetric Kuramoto--Sakaguchi anti-phase ($\psi = \pi$) spectral stability and instability:
for $\varepsilon > 0$, $K > 0$, and $\tau > 0$, both effective slopes equal
$-\varepsilon K \cos(\Omega\tau + \beta)$, so the anti-phase state is spectrally stable if and only
if $\cos(\Omega\tau + \beta) < 0$, and possesses a strictly positive real characteristic root if
and only if $\cos(\Omega\tau + \beta) > 0$. -/
theorem kuramotoSakaguchi_antiPhase_stability {ε τ K β Ω : ℝ}
    (hε : 0 < ε) (hτ : 0 < τ) (hK : 0 < K) :
    let H := kuramotoSakaguchiCoupling K β
    delayedPairSlopeA ε τ H Ω Real.pi = -(ε * K * Real.cos (Ω * τ + β)) ∧
    delayedPairSlopeB ε τ H Ω Real.pi = -(ε * K * Real.cos (Ω * τ + β)) ∧
    (IsSpectrallyStableDelayedPair
        (delayedPairSlopeA ε τ H Ω Real.pi) (delayedPairSlopeB ε τ H Ω Real.pi) τ ↔
      Real.cos (Ω * τ + β) < 0) ∧
    ((∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly
        (delayedPairSlopeA ε τ H Ω Real.pi) (delayedPairSlopeB ε τ H Ω Real.pi) τ (x : ℂ) = 0) ↔
      0 < Real.cos (Ω * τ + β)) := by
  intro H
  have hcos1 : Real.cos (Real.pi - Ω * τ - β) = -Real.cos (Ω * τ + β) := by
    rw [show Real.pi - Ω * τ - β = Real.pi - (Ω * τ + β) by ring, Real.cos_pi_sub]
  have hcos2 : Real.cos (-Real.pi - Ω * τ - β) = -Real.cos (Ω * τ + β) := by
    rw [show -Real.pi - Ω * τ - β = -(Ω * τ + β + Real.pi) by ring, Real.cos_neg, Real.cos_add_pi]
  have ha : delayedPairSlopeA ε τ H Ω Real.pi = -(ε * K * Real.cos (Ω * τ + β)) := by
    rw [delayedPairSlopeA_kuramotoSakaguchi, hcos1]; ring
  have hb : delayedPairSlopeB ε τ H Ω Real.pi = -(ε * K * Real.cos (Ω * τ + β)) := by
    rw [delayedPairSlopeB_kuramotoSakaguchi, hcos2]; ring
  set s := -(ε * K * Real.cos (Ω * τ + β))
  have hεK : 0 < ε * K := mul_pos hε hK
  have hs_pos_iff : 0 < s ↔ Real.cos (Ω * τ + β) < 0 := by
    dsimp [s]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith [mul_neg_of_pos_of_neg hεK h]⟩
  have hs_neg_iff : s < 0 ↔ 0 < Real.cos (Ω * τ + β) := by
    dsimp [s]; rw [neg_lt_zero, mul_pos_iff_of_pos_left hεK]
  refine ⟨ha, hb, ?_, ?_⟩
  · rw [ha, hb, isSpectrallyStableDelayedPair_iff_of_pos hτ, ← hs_pos_iff]
    exact ⟨fun ⟨h1, _⟩ ↦ by linarith,
      fun hs ↦ ⟨by linarith, by nlinarith [mul_pos hτ (mul_pos hs hs)]⟩⟩
  · rw [ha, hb, exists_pos_real_root_iff hτ, ← hs_neg_iff]
    refine ⟨?_, fun hs ↦ Or.inl (by linarith)⟩
    rintro (h1 | h2)
    · linarith
    · by_contra! hs_nn
      nlinarith [mul_nonneg hτ.le (mul_self_nonneg s)]

/-- Concrete Kuramoto--Sakaguchi delay-induced destabilization witness:
with $K_1 = 2$, $K_2 = 1$, $\beta_1 = 0$, $\beta_2 = \pi$, $\varepsilon = 1$, and
$\omega_1 = \omega_2 = 0$, the phase-locked state $(\Omega, \psi) = (0, 0)$ exists for all delays
$\tau$, has opposite-sign effective slopes $a = 2$ and $b = -1$, is spectrally stable at
$\tau_1 = 1/8$, acquires a double zero root with all nonzero roots in the open left half-plane
at $\tau_c = 1/4$, and develops a strictly positive real root at $\tau_2 = 1$. -/
theorem exists_kuramotoSakaguchi_destabilization_witness :
    ∃ ω₁ ω₂ ε K₁ K₂ β₁ β₂ Ω ψ τ₁ τc τ₂ : ℝ,
      0 < ε ∧ 0 < K₁ ∧ 0 < K₂ ∧
      0 < τ₁ ∧ τ₁ < τc ∧ τc < τ₂ ∧
      delayedPhaseLockResidual ω₁ ω₂ ε τ₁
        (kuramotoSakaguchiCoupling K₁ β₁) (kuramotoSakaguchiCoupling K₂ β₂) Ω ψ ∧
      delayedPhaseLockResidual ω₁ ω₂ ε τc
        (kuramotoSakaguchiCoupling K₁ β₁) (kuramotoSakaguchiCoupling K₂ β₂) Ω ψ ∧
      delayedPhaseLockResidual ω₁ ω₂ ε τ₂
        (kuramotoSakaguchiCoupling K₁ β₁) (kuramotoSakaguchiCoupling K₂ β₂) Ω ψ ∧
      IsSpectrallyStableDelayedPair
        (delayedPairSlopeA ε τ₁ (kuramotoSakaguchiCoupling K₁ β₁) Ω ψ)
        (delayedPairSlopeB ε τ₁ (kuramotoSakaguchiCoupling K₂ β₂) Ω ψ) τ₁ ∧
      deriv (delayedPairCharQuasipoly
        (delayedPairSlopeA ε τc (kuramotoSakaguchiCoupling K₁ β₁) Ω ψ)
        (delayedPairSlopeB ε τc (kuramotoSakaguchiCoupling K₂ β₂) Ω ψ) τc) 0 = 0 ∧
      iteratedDeriv 2 (delayedPairCharQuasipoly
        (delayedPairSlopeA ε τc (kuramotoSakaguchiCoupling K₁ β₁) Ω ψ)
        (delayedPairSlopeB ε τc (kuramotoSakaguchiCoupling K₂ β₂) Ω ψ) τc) 0 ≠ 0 ∧
      (∀ z : ℂ, delayedPairCharQuasipoly
        (delayedPairSlopeA ε τc (kuramotoSakaguchiCoupling K₁ β₁) Ω ψ)
        (delayedPairSlopeB ε τc (kuramotoSakaguchiCoupling K₂ β₂) Ω ψ) τc z = 0 →
        z ≠ 0 → z.re < 0) ∧
      (∃ x : ℝ, 0 < x ∧ delayedPairCharQuasipoly
        (delayedPairSlopeA ε τ₂ (kuramotoSakaguchiCoupling K₁ β₁) Ω ψ)
        (delayedPairSlopeB ε τ₂ (kuramotoSakaguchiCoupling K₂ β₂) Ω ψ) τ₂ (x : ℂ) = 0) := by
  have ha : ∀ τ : ℝ, delayedPairSlopeA 1 τ (kuramotoSakaguchiCoupling 2 0) 0 0 = 2 := fun τ ↦ by
    simp [delayedPairSlopeA_apply]
  have hb : ∀ τ : ℝ, delayedPairSlopeB 1 τ (kuramotoSakaguchiCoupling 1 Real.pi) 0 0 = -1 :=
    fun τ ↦ by simp [delayedPairSlopeB_apply]
  refine ⟨0, 0, 1, 2, 1, 0, Real.pi, 0, 0, 1 / 8, 1 / 4, 1,
    zero_lt_one, by norm_num, zero_lt_one, by norm_num, by norm_num, by norm_num,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [delayedPhaseLockResidual_iff, kuramotoSakaguchiCoupling_apply]
  · simp [delayedPhaseLockResidual_iff, kuramotoSakaguchiCoupling_apply]
  · simp [delayedPhaseLockResidual_iff, kuramotoSakaguchiCoupling_apply]
  · rw [ha, hb]
    exact isSpectrallyStableDelayedPair_of_mul_neg (by norm_num) (by norm_num) (by norm_num)
  · rw [ha, hb, deriv_delayedPairCharQuasipoly_zero]
    norm_num
  · rw [ha, hb, iteratedDeriv_two_delayedPairCharQuasipoly_zero]
    norm_num
  · rw [ha, hb]
    intro z hz hz0
    rcases eq_or_lt_of_le (re_le_zero_of_mul_neg_add_pos_crit_nonneg (a := 2) (b := -1)
        (η := 1 / 4) (by norm_num) (by norm_num) (by norm_num) hz) with hre | hlt
    · exact absurd (eq_zero_of_re_eq_zero hz hre) hz0
    · exact hlt
  · rw [ha, hb]
    exact exists_pos_real_root_of_mul_neg_add_pos_crit_neg (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end FirstFourierReduction

end Dynamics
