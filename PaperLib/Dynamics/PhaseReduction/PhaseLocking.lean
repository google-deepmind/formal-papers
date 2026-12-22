module

public import PaperLib.Dynamics.PhaseReduction.Isochrons
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Periodic-Forcing Phase Locking, Adler Equation, and Coupled Oscillator Networks

This module develops reusable phase-reduction theory for periodically forced oscillators and
coupled oscillator networks on real inner-product spaces:

1. **Periodic forcing and phase locking**: frequency detuning $\Delta = \omega - \Omega$, slow
   phase-difference coordinates $\delta\phi(t) = \phi(t) - \Omega t$ and inverse fast-phase
   reconstruction, first-order perturbed-gradient phase-difference evolution, periodic-forcing
   phase-coupling functions $\Gamma(\delta\phi)$ (both state-independent and state-dependent),
   time-to-phase averaging over one forcing period $T = 2\pi / \Omega$, averaged phase-difference
   equilibria (`IsPhaseLocked`) and linear stability (`IsLinearlyStablePhaseLock`), and
   intermediate-value existence criteria on intervals and on $[0, 2\pi]$.
2. **Classical Adler equation**: sinusoidal coupling $\Gamma_K(\delta\phi) = -K \sin(\delta\phi)$,
   exact locking-range characterization $|\Delta| \le K$, explicit stable and unstable phase-locked
   equilibria $\arcsin(\Delta / K)$ and $\pi - \arcsin(\Delta / K)$, linear stability and
   instability for $|\Delta| < K$, and non-vacuity / separation witnesses.
3. **Coupled oscillator network phase reduction**: bivariate network coupling
   $\langle Z(\phi_i), H(\chi(\phi_i), \chi(\phi_j)) \rangle$, pairwise phase-coupling function
   $\Gamma(\delta\phi)$, $2\pi$-periodicity, diagonal shift reduction to phase differences
   $\psi_j - \psi_i$, time-to-phase averaging for finite oscillator networks, heterogeneous
   frequency shifts, homogeneous and heterogeneous averaged network phase dynamics with uniform
   phase-shift invariance, finite basis dictionary expansions, and a harmonic diffusive-coupling
   witness recovering sinusoidal Kuramoto coupling.

## Main declarations

- `Dynamics.freqDetuning`, `Dynamics.forcingPhaseDiff`, `Dynamics.fastPhaseFromDiff`,
  `HasDerivAt.forcingPhaseDiff`, `HasDerivAt.fastPhaseFromDiff`,
  `HasDerivAt.forcingPhaseDiff_of_perturbed_gradient`: slow/fast phase-difference coordinates and
  differentiation rules.
- `Dynamics.periodicForcingCoupling`, `Dynamics.statePeriodicForcingCoupling`,
  `Dynamics.periodAverage_periodicForcing_eq_periodicForcingCoupling`,
  `Dynamics.periodAverage_statePeriodicForcing_eq_statePeriodicForcingCoupling`:
  periodic-forcing coupling functions and period-to-phase averaging.
- `Dynamics.averagedPhaseDiffRHS`, `Dynamics.IsPhaseLocked`, `Dynamics.IsLinearlyStablePhaseLock`,
  `Dynamics.hasDerivAt_const_iff_isPhaseLocked`, `Dynamics.exists_isPhaseLocked_of_mem_Icc`,
  `Dynamics.exists_isPhaseLocked_Icc_two_pi`, `Dynamics.exists_isPhaseLocked_Icc_two_pi_iff`:
  averaged phase-locking equilibria, linear stability, and locking-range existence.
- `Dynamics.adlerCoupling`, `Dynamics.adlerStablePhase`, `Dynamics.adlerUnstablePhase`,
  `Dynamics.abs_detuning_le_of_isPhaseLocked_adlerCoupling`,
  `Dynamics.isPhaseLocked_adlerStablePhase`, `Dynamics.isPhaseLocked_adlerUnstablePhase`,
  `Dynamics.exists_isPhaseLocked_adlerCoupling_iff`,
  `Dynamics.isLinearlyStablePhaseLock_adlerStablePhase`,
  `Dynamics.not_isLinearlyStablePhaseLock_adlerUnstablePhase`,
  `Dynamics.exists_isLinearlyStablePhaseLock_witness`,
  `Dynamics.exists_not_isPhaseLocked_witness`,
  `Dynamics.exists_isPhaseLocked_not_isLinearlyStablePhaseLock_witness`:
  Adler locking tongue, stability dichotomy, and witnesses.
- `Dynamics.bivariateNetworkCoupling`, `Dynamics.pairwisePhaseCoupling`,
  `Dynamics.periodic_pairwisePhaseCoupling`,
  `Dynamics.phaseAverage_bivariate_sub_eq_pairwisePhaseCoupling`,
  `Dynamics.periodAverage_networkSlowPhase_eq_pairwisePhaseCoupling`,
  `Dynamics.averagedNetworkPhaseRHS`, `Dynamics.heterogeneousFreqShift`,
  `Dynamics.periodAverage_heterogeneousDrift_eq_heterogeneousFreqShift`,
  `Dynamics.averagedHeterogeneousNetworkPhaseRHS`, `Dynamics.basisPhaseCoupling`,
  `Dynamics.periodic_basisPhaseCoupling`, `Dynamics.pairwisePhaseCoupling_sum_basis`,
  `Dynamics.pairwisePhaseCoupling_harmonic_diffusive`:
  coupled oscillator network phase reduction, heterogeneous shifts, and basis dictionary expansions.

## References

* Stephen Coombes, Mustafa Sayli, Rüdiger Thul, Rachel Nicks, Mason A Porter, et al.,
  *Oscillatory networks: Insights from piecewise-linear modeling*, arXiv:2308.09655 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Dynamics

/-! ### Slow phase-difference coordinates and frequency detuning -/

section PhaseDifference

/-- Frequency detuning $\Delta = \omega - \Omega$ between an oscillator's natural angular frequency
$\omega$ and a periodic forcing frequency $\Omega$. -/
def freqDetuning (w Ω : ℝ) : ℝ :=
  w - Ω

theorem freqDetuning_def (w Ω : ℝ) :
    freqDetuning w Ω = w - Ω :=
  rfl

@[simp]
theorem freqDetuning_self (w : ℝ) :
    freqDetuning w w = 0 :=
  sub_self w

@[simp]
theorem freqDetuning_zero_right (w : ℝ) :
    freqDetuning w 0 = w :=
  sub_zero w

theorem freqDetuning_eq_zero_iff (w Ω : ℝ) :
    freqDetuning w Ω = 0 ↔ w = Ω :=
  sub_eq_zero

theorem freqDetuning_add_right (w Ω : ℝ) :
    freqDetuning w Ω + Ω = w :=
  sub_add_cancel w Ω

/-- Slow phase difference $\delta\phi(t) = \phi(t) - \Omega t$ in the co-rotating frame of a
periodic forcing with angular frequency $\Omega$. -/
def forcingPhaseDiff (Ω : ℝ) (ϕ : ℝ → ℝ) (t : ℝ) : ℝ :=
  ϕ t - Ω * t

theorem forcingPhaseDiff_def (Ω : ℝ) (ϕ : ℝ → ℝ) (t : ℝ) :
    forcingPhaseDiff Ω ϕ t = ϕ t - Ω * t :=
  rfl

/-- Reconstruction of the fast phase $\phi(t) = \delta\phi(t) + \Omega t$ from a slow phase
difference $\delta\phi$ and forcing angular frequency $\Omega$. -/
def fastPhaseFromDiff (Ω : ℝ) (δϕ : ℝ → ℝ) (t : ℝ) : ℝ :=
  δϕ t + Ω * t

theorem fastPhaseFromDiff_def (Ω : ℝ) (δϕ : ℝ → ℝ) (t : ℝ) :
    fastPhaseFromDiff Ω δϕ t = δϕ t + Ω * t :=
  rfl

@[simp]
theorem forcingPhaseDiff_zero (Ω : ℝ) (ϕ : ℝ → ℝ) :
    forcingPhaseDiff Ω ϕ 0 = ϕ 0 := by
  simp only [forcingPhaseDiff_def, mul_zero, sub_zero]

@[simp]
theorem forcingPhaseDiff_zero_freq (ϕ : ℝ → ℝ) (t : ℝ) :
    forcingPhaseDiff 0 ϕ t = ϕ t := by
  simp only [forcingPhaseDiff_def, zero_mul, sub_zero]

@[simp]
theorem fastPhaseFromDiff_zero (Ω : ℝ) (δϕ : ℝ → ℝ) :
    fastPhaseFromDiff Ω δϕ 0 = δϕ 0 := by
  simp only [fastPhaseFromDiff_def, mul_zero, add_zero]

@[simp]
theorem fastPhaseFromDiff_zero_freq (δϕ : ℝ → ℝ) (t : ℝ) :
    fastPhaseFromDiff 0 δϕ t = δϕ t := by
  simp only [fastPhaseFromDiff_def, zero_mul, add_zero]

@[simp]
theorem fastPhaseFromDiff_forcingPhaseDiff (Ω : ℝ) (ϕ : ℝ → ℝ) (t : ℝ) :
    fastPhaseFromDiff Ω (forcingPhaseDiff Ω ϕ) t = ϕ t := by
  simp only [fastPhaseFromDiff_def, forcingPhaseDiff_def, sub_add_cancel]

@[simp]
theorem forcingPhaseDiff_fastPhaseFromDiff (Ω : ℝ) (δϕ : ℝ → ℝ) (t : ℝ) :
    forcingPhaseDiff Ω (fastPhaseFromDiff Ω δϕ) t = δϕ t := by
  simp only [forcingPhaseDiff_def, fastPhaseFromDiff_def, add_sub_cancel_right]

/-- Differentiation rule for the slow phase difference: if $\phi$ has derivative $v$ at $t$, then
$s \mapsto \phi(s) - \Omega s$ has derivative $\Delta(v, \Omega) = v - \Omega$ at $t$. -/
theorem _root_.HasDerivAt.forcingPhaseDiff {Ω : ℝ} {ϕ : ℝ → ℝ} {v t : ℝ}
    (hϕ : HasDerivAt ϕ v t) :
    HasDerivAt (forcingPhaseDiff Ω ϕ) (freqDetuning v Ω) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul Ω
  exact hϕ.sub hlin

/-- Differentiation rule for reconstructing the fast phase: if $\delta\phi$ has derivative $v$ at
$t$, then $s \mapsto \delta\phi(s) + \Omega s$ has derivative $v + \Omega$ at $t$. -/
theorem _root_.HasDerivAt.fastPhaseFromDiff {Ω : ℝ} {δϕ : ℝ → ℝ} {v t : ℝ}
    (hδϕ : HasDerivAt δϕ v t) :
    HasDerivAt (fastPhaseFromDiff Ω δϕ) (v + Ω) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ Ω * s) Ω t := by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul Ω
  exact hδϕ.add hlin

/-- Perturbed Hilbert-space phase reduction in the co-rotating forcing frame: if $x$ solves
$\dot{x} = F(x) + P(x, t)$ at $t$ and the phase map $\phi$ has gradient $g$ at $x(t)$ with
$\langle g, F(x(t)) \rangle = \omega$, then the slow phase difference $\phi(x(s)) - \Omega s$ has
derivative $(\omega - \Omega) + \langle g, P(x(t), t) \rangle$ at $t$. -/
theorem _root_.HasDerivAt.forcingPhaseDiff_of_perturbed_gradient
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {x : ℝ → E} {F : E → E} {P : E → ℝ → E} {ϕ : E → ℝ} {g : E} {t w Ω : ℝ}
    (hx : HasDerivAt x (F (x t) + P (x t) t) t) (hϕ : HasGradientAt ϕ g (x t))
    (hw : ⟪g, F (x t)⟫ = w) :
    HasDerivAt (forcingPhaseDiff Ω (fun s ↦ ϕ (x s)))
      (freqDetuning w Ω + ⟪g, P (x t) t⟫) t := by
  have h := (hx.phase_of_perturbed_gradient hϕ hw).forcingPhaseDiff (Ω := Ω)
  refine h.congr_deriv ?_
  rw [freqDetuning_def, freqDetuning_def]
  ring

end PhaseDifference

/-! ### Periodic-forcing phase coupling and averaging -/

section PeriodicForcing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Phase-averaged coupling function
$\Gamma(\delta\phi) = (2\pi)^{-1} \int_0^{2\pi}
  \langle Z(\delta\phi + \theta), f(\theta / \Omega) \rangle\,d\theta$
for an additive periodic forcing $f$ at angular frequency $\Omega$. -/
noncomputable def periodicForcingCoupling (Z : ℝ → E) (f : ℝ → E) (Ω δϕ : ℝ) : ℝ :=
  phaseAverage (fun θ ↦ ⟪Z (δϕ + θ), f (θ / Ω)⟫)

theorem periodicForcingCoupling_def (Z : ℝ → E) (f : ℝ → E) (Ω δϕ : ℝ) :
    periodicForcingCoupling Z f Ω δϕ = phaseAverage (fun θ ↦ ⟪Z (δϕ + θ), f (θ / Ω)⟫) :=
  rfl

/-- Phase-averaged coupling function
$\Gamma(\delta\phi) = (2\pi)^{-1} \int_0^{2\pi}
  \langle Z(\delta\phi + \theta), P(\chi(\delta\phi + \theta), \theta / \Omega) \rangle\,d\theta$
for a state-dependent periodic forcing $P(x, t)$ along a limit-cycle parametrization $\chi$. -/
noncomputable def statePeriodicForcingCoupling (Z χ : ℝ → E) (P : E → ℝ → E)
    (Ω δϕ : ℝ) : ℝ :=
  phaseAverage (fun θ ↦ ⟪Z (δϕ + θ), P (χ (δϕ + θ)) (θ / Ω)⟫)

theorem statePeriodicForcingCoupling_def (Z χ : ℝ → E) (P : E → ℝ → E) (Ω δϕ : ℝ) :
    statePeriodicForcingCoupling Z χ P Ω δϕ =
      phaseAverage (fun θ ↦ ⟪Z (δϕ + θ), P (χ (δϕ + θ)) (θ / Ω)⟫) :=
  rfl

@[simp]
theorem periodicForcingCoupling_zero_left (f : ℝ → E) (Ω δϕ : ℝ) :
    periodicForcingCoupling (fun _ ↦ (0 : E)) f Ω δϕ = 0 := by
  simp only [periodicForcingCoupling_def, inner_zero_left, phaseAverage_const]

@[simp]
theorem periodicForcingCoupling_zero_right (Z : ℝ → E) (Ω δϕ : ℝ) :
    periodicForcingCoupling Z (fun _ ↦ (0 : E)) Ω δϕ = 0 := by
  simp only [periodicForcingCoupling_def, inner_zero_right, phaseAverage_const]

@[simp]
theorem periodicForcingCoupling_smul_right (Z : ℝ → E) (c : ℝ) (f : ℝ → E) (Ω δϕ : ℝ) :
    periodicForcingCoupling Z (fun t ↦ c • f t) Ω δϕ = c * periodicForcingCoupling Z f Ω δϕ := by
  simp only [periodicForcingCoupling_def, inner_smul_right, phaseAverage_smul]

@[simp]
theorem statePeriodicForcingCoupling_const_state (Z χ : ℝ → E) (f : ℝ → E) (Ω δϕ : ℝ) :
    statePeriodicForcingCoupling Z χ (fun _ t ↦ f t) Ω δϕ =
      periodicForcingCoupling Z f Ω δϕ :=
  rfl

/-- If the phase sensitivity curve $Z$ is $2\pi$-periodic, then the additive periodic-forcing
coupling function is $2\pi$-periodic in the phase difference $\delta\phi$. -/
theorem periodic_periodicForcingCoupling {Z : ℝ → E}
    (hZ : Function.Periodic Z (2 * Real.pi)) (f : ℝ → E) (Ω : ℝ) :
    Function.Periodic (periodicForcingCoupling Z f Ω) (2 * Real.pi) := by
  intro δϕ
  rw [periodicForcingCoupling_def, periodicForcingCoupling_def]
  congr 1
  funext θ
  rw [add_right_comm δϕ (2 * Real.pi) θ, hZ (δϕ + θ)]

/-- If both $Z$ and $\chi$ are $2\pi$-periodic, then the state-dependent periodic-forcing coupling
function is $2\pi$-periodic in the phase difference $\delta\phi$. -/
theorem periodic_statePeriodicForcingCoupling {Z χ : ℝ → E}
    (hZ : Function.Periodic Z (2 * Real.pi)) (hχ : Function.Periodic χ (2 * Real.pi))
    (P : E → ℝ → E) (Ω : ℝ) :
    Function.Periodic (statePeriodicForcingCoupling Z χ P Ω) (2 * Real.pi) := by
  intro δϕ
  rw [statePeriodicForcingCoupling_def, statePeriodicForcingCoupling_def]
  congr 1
  funext θ
  rw [add_right_comm δϕ (2 * Real.pi) θ, hZ (δϕ + θ), hχ (δϕ + θ)]

/-- Time-to-phase averaging for additive periodic forcing: for $\Omega > 0$ and period
$T = 2\pi / \Omega$, the period average of $\langle Z(\delta\phi + \Omega t), f(t) \rangle$ over
$[0, T]$ equals `Dynamics.periodicForcingCoupling Z f Ω δϕ`. -/
theorem periodAverage_periodicForcing_eq_periodicForcingCoupling {Z f : ℝ → E} {T Ω : ℝ}
    (hΩ : 0 < Ω) (hT : T = 2 * Real.pi / Ω) (δϕ : ℝ) :
    periodAverage T (fun t ↦ ⟪Z (δϕ + Ω * t), f t⟫) =
      periodicForcingCoupling Z f Ω δϕ := by
  have hfun : (fun t ↦ ⟪Z (δϕ + Ω * t), f t⟫) =
      fun t ↦ ⟪Z (δϕ + Ω * t), f (Ω * t / Ω)⟫ := by
    funext t
    rw [mul_div_cancel_left₀ t hΩ.ne']
  rw [hfun, periodicForcingCoupling_def]
  exact periodAverage_comp_mul_eq_phaseAverage hΩ hT (fun θ ↦ ⟪Z (δϕ + θ), f (θ / Ω)⟫)

/-- Time-to-phase averaging for state-dependent periodic forcing: for $\Omega > 0$ and period
$T = 2\pi / \Omega$, the period average of
$\langle Z(\delta\phi + \Omega t), P(\chi(\delta\phi + \Omega t), t) \rangle$ over $[0, T]$ equals
`Dynamics.statePeriodicForcingCoupling Z χ P Ω δϕ`. -/
theorem periodAverage_statePeriodicForcing_eq_statePeriodicForcingCoupling
    {Z χ : ℝ → E} {P : E → ℝ → E} {T Ω : ℝ}
    (hΩ : 0 < Ω) (hT : T = 2 * Real.pi / Ω) (δϕ : ℝ) :
    periodAverage T (fun t ↦ ⟪Z (δϕ + Ω * t), P (χ (δϕ + Ω * t)) t⟫) =
      statePeriodicForcingCoupling Z χ P Ω δϕ := by
  have hfun : (fun t ↦ ⟪Z (δϕ + Ω * t), P (χ (δϕ + Ω * t)) t⟫) =
      fun t ↦ ⟪Z (δϕ + Ω * t), P (χ (δϕ + Ω * t)) (Ω * t / Ω)⟫ := by
    funext t
    rw [mul_div_cancel_left₀ t hΩ.ne']
  rw [hfun, statePeriodicForcingCoupling_def]
  exact periodAverage_comp_mul_eq_phaseAverage hΩ hT
    (fun θ ↦ ⟪Z (δϕ + θ), P (χ (δϕ + θ)) (θ / Ω)⟫)

end PeriodicForcing

/-! ### Averaged phase-locking equilibria and linear stability -/

section PhaseLocking

/-- Right-hand side $\Delta + \Gamma(\delta\phi)$ of the averaged slow phase-difference equation
$\dot{\delta\phi} = \Delta + \Gamma(\delta\phi)$. -/
def averagedPhaseDiffRHS (Δ : ℝ) (Γ : ℝ → ℝ) (δϕ : ℝ) : ℝ :=
  Δ + Γ δϕ

theorem averagedPhaseDiffRHS_def (Δ : ℝ) (Γ : ℝ → ℝ) (δϕ : ℝ) :
    averagedPhaseDiffRHS Δ Γ δϕ = Δ + Γ δϕ :=
  rfl

/-- A phase difference $\delta\phi^*$ is phase-locked for detuning $\Delta$ and coupling function
$\Gamma$ if it is an equilibrium of the averaged phase-difference equation:
$\Delta + \Gamma(\delta\phi^*) = 0$. -/
def IsPhaseLocked (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar : ℝ) : Prop :=
  averagedPhaseDiffRHS Δ Γ δϕStar = 0

theorem isPhaseLocked_def (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar : ℝ) :
    IsPhaseLocked Δ Γ δϕStar = (averagedPhaseDiffRHS Δ Γ δϕStar = 0) :=
  rfl

@[simp]
theorem isPhaseLocked_iff (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar : ℝ) :
    IsPhaseLocked Δ Γ δϕStar ↔ Δ + Γ δϕStar = 0 :=
  Iff.rfl

theorem isPhaseLocked_iff_eq_neg (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar : ℝ) :
    IsPhaseLocked Δ Γ δϕStar ↔ Γ δϕStar = -Δ := by
  rw [isPhaseLocked_iff, add_eq_zero_iff_eq_neg']

/-- A phase difference $\delta\phi^*$ is a linearly stable phase-locked equilibrium if it is
phase-locked and $\Gamma$ has a strictly negative derivative at $\delta\phi^*$. Using
`HasDerivAt` directly avoids the totalized `deriv = 0` default at non-differentiable points. -/
def IsLinearlyStablePhaseLock (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar : ℝ) : Prop :=
  IsPhaseLocked Δ Γ δϕStar ∧ ∃ d < 0, HasDerivAt Γ d δϕStar

theorem isLinearlyStablePhaseLock_def (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar : ℝ) :
    IsLinearlyStablePhaseLock Δ Γ δϕStar =
      (IsPhaseLocked Δ Γ δϕStar ∧ ∃ d < 0, HasDerivAt Γ d δϕStar) :=
  rfl

@[simp]
theorem isLinearlyStablePhaseLock_iff (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar : ℝ) :
    IsLinearlyStablePhaseLock Δ Γ δϕStar ↔
      Δ + Γ δϕStar = 0 ∧ ∃ d < 0, HasDerivAt Γ d δϕStar :=
  Iff.rfl

theorem IsLinearlyStablePhaseLock.isPhaseLocked {Δ : ℝ} {Γ : ℝ → ℝ} {δϕStar : ℝ}
    (h : IsLinearlyStablePhaseLock Δ Γ δϕStar) :
    IsPhaseLocked Δ Γ δϕStar :=
  h.1

theorem IsLinearlyStablePhaseLock.deriv_neg {Δ : ℝ} {Γ : ℝ → ℝ} {δϕStar : ℝ}
    (h : IsLinearlyStablePhaseLock Δ Γ δϕStar) :
    deriv Γ δϕStar < 0 := by
  obtain ⟨_, d, hd_neg, hd⟩ := h
  rwa [hd.deriv]

/-- A constant slow phase difference $s \mapsto \delta\phi^*$ solves the averaged phase-difference
equation at $t$ if and only if $\delta\phi^*$ is phase-locked. -/
theorem hasDerivAt_const_iff_isPhaseLocked (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar t : ℝ) :
    HasDerivAt (fun _ : ℝ ↦ δϕStar) (averagedPhaseDiffRHS Δ Γ δϕStar) t ↔
      IsPhaseLocked Δ Γ δϕStar := by
  constructor
  · intro h
    exact h.unique (hasDerivAt_const t δϕStar)
  · intro h
    rw [isPhaseLocked_def] at h
    rw [h]
    exact hasDerivAt_const t δϕStar

/-- Intermediate-value existence of a phase-locked equilibrium: if $\Gamma$ is continuous on
$[a, b]$ and $-\Delta$ lies between $\Gamma(x_1)$ and $\Gamma(x_2)$ for two points
$x_1, x_2 \in [a, b]$, then there exists $\delta\phi^* \in [a, b]$ with
`Dynamics.IsPhaseLocked Δ Γ δϕStar`. -/
theorem exists_isPhaseLocked_of_mem_Icc {Δ a b : ℝ} {Γ : ℝ → ℝ}
    (hcont : ContinuousOn Γ (Set.Icc a b))
    {x₁ x₂ : ℝ} (hx₁ : x₁ ∈ Set.Icc a b) (hx₂ : x₂ ∈ Set.Icc a b)
    (hΔ : -Δ ∈ Set.Icc (Γ x₁) (Γ x₂)) :
    ∃ δϕStar ∈ Set.Icc a b, IsPhaseLocked Δ Γ δϕStar := by
  rcases le_total x₁ x₂ with hle | hle
  · have hsub : Set.Icc x₁ x₂ ⊆ Set.Icc a b := Set.Icc_subset_Icc hx₁.1 hx₂.2
    obtain ⟨δϕStar, hδϕ, hval⟩ := intermediate_value_Icc hle (hcont.mono hsub) hΔ
    exact ⟨δϕStar, hsub hδϕ, (isPhaseLocked_iff_eq_neg Δ Γ δϕStar).mpr hval⟩
  · have hsub : Set.Icc x₂ x₁ ⊆ Set.Icc a b := Set.Icc_subset_Icc hx₂.1 hx₁.2
    obtain ⟨δϕStar, hδϕ, hval⟩ := intermediate_value_Icc' hle (hcont.mono hsub) hΔ
    exact ⟨δϕStar, hsub hδϕ, (isPhaseLocked_iff_eq_neg Δ Γ δϕStar).mpr hval⟩

/-- Existence of a phase-locked equilibrium on one full phase cycle $[0, 2\pi]$ whenever $-\Delta$
lies in the closed interval between the infimum and supremum of a continuous coupling function
$\Gamma$ on $[0, 2\pi]$. -/
theorem exists_isPhaseLocked_Icc_two_pi {Δ : ℝ} {Γ : ℝ → ℝ}
    (hcont : ContinuousOn Γ (Set.Icc 0 (2 * Real.pi)))
    (hΔ : -Δ ∈ Set.Icc (sInf (Γ '' Set.Icc 0 (2 * Real.pi)))
      (sSup (Γ '' Set.Icc 0 (2 * Real.pi)))) :
    ∃ δϕStar ∈ Set.Icc 0 (2 * Real.pi), IsPhaseLocked Δ Γ δϕStar := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    ⟨0, Set.left_mem_Icc.mpr Real.two_pi_pos.le⟩
  obtain ⟨x₁, hx₁, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  obtain ⟨x₂, hx₂, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hcont
  have hmin_eq : sInf (Γ '' Set.Icc 0 (2 * Real.pi)) = Γ x₁ :=
    IsLeast.csInf_eq ⟨⟨x₁, hx₁, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  have hmax_eq : sSup (Γ '' Set.Icc 0 (2 * Real.pi)) = Γ x₂ :=
    IsGreatest.csSup_eq ⟨⟨x₂, hx₂, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmax hy⟩
  rw [hmin_eq, hmax_eq] at hΔ
  exact exists_isPhaseLocked_of_mem_Icc hcont hx₁ hx₂ hΔ

/-- Exact characterization of the phase-locking range on $[0, 2\pi]$ for a continuous coupling
function $\Gamma$: a phase-locked equilibrium exists in $[0, 2\pi]$ if and only if $-\Delta$ lies
between the minimum and maximum of $\Gamma$ on $[0, 2\pi]$. -/
theorem exists_isPhaseLocked_Icc_two_pi_iff {Δ : ℝ} {Γ : ℝ → ℝ}
    (hcont : ContinuousOn Γ (Set.Icc 0 (2 * Real.pi))) :
    (∃ δϕStar ∈ Set.Icc 0 (2 * Real.pi), IsPhaseLocked Δ Γ δϕStar) ↔
      -Δ ∈ Set.Icc (sInf (Γ '' Set.Icc 0 (2 * Real.pi)))
        (sSup (Γ '' Set.Icc 0 (2 * Real.pi))) := by
  constructor
  · rintro ⟨δϕStar, hmem, hlock⟩
    have hcomp : IsCompact (Γ '' Set.Icc 0 (2 * Real.pi)) :=
      isCompact_Icc.image_of_continuousOn hcont
    have hval : Γ δϕStar = -Δ := (isPhaseLocked_iff_eq_neg Δ Γ δϕStar).mp hlock
    rw [← hval]
    exact ⟨csInf_le hcomp.bddBelow ⟨δϕStar, hmem, rfl⟩,
      le_csSup hcomp.bddAbove ⟨δϕStar, hmem, rfl⟩⟩
  · exact exists_isPhaseLocked_Icc_two_pi hcont

end PhaseLocking

/-! ### Classical Adler equation -/

section AdlerEquation

/-- Classical Adler sinusoidal phase-coupling function
$\Gamma_K(\delta\phi) = -K \sin(\delta\phi)$. -/
noncomputable def adlerCoupling (K : ℝ) (δϕ : ℝ) : ℝ :=
  -K * Real.sin δϕ

theorem adlerCoupling_def (K : ℝ) (δϕ : ℝ) :
    adlerCoupling K δϕ = -K * Real.sin δϕ :=
  rfl

/-- Stable phase-locked equilibrium $\arcsin(\Delta / K)$ of the classical Adler equation
$\dot{\delta\phi} = \Delta - K \sin(\delta\phi)$ for $K > 0$ and $|\Delta| \le K$. -/
noncomputable def adlerStablePhase (Δ K : ℝ) : ℝ :=
  Real.arcsin (Δ / K)

theorem adlerStablePhase_def (Δ K : ℝ) :
    adlerStablePhase Δ K = Real.arcsin (Δ / K) :=
  rfl

/-- Unstable phase-locked equilibrium $\pi - \arcsin(\Delta / K)$ of the classical Adler equation
$\dot{\delta\phi} = \Delta - K \sin(\delta\phi)$ for $K > 0$ and $|\Delta| \le K$. -/
noncomputable def adlerUnstablePhase (Δ K : ℝ) : ℝ :=
  Real.pi - Real.arcsin (Δ / K)

theorem adlerUnstablePhase_def (Δ K : ℝ) :
    adlerUnstablePhase Δ K = Real.pi - Real.arcsin (Δ / K) :=
  rfl

/-- The Adler coupling function $\delta\phi \mapsto -K \sin(\delta\phi)$ is $2\pi$-periodic. -/
theorem periodic_adlerCoupling (K : ℝ) :
    Function.Periodic (adlerCoupling K) (2 * Real.pi) := by
  intro δϕ
  simp only [adlerCoupling_def, Real.sin_add_two_pi]

/-- Derivative of the Adler coupling function: $\Gamma_K'(\delta\phi) = -K \cos(\delta\phi)$. -/
theorem hasDerivAt_adlerCoupling (K δϕ : ℝ) :
    HasDerivAt (adlerCoupling K) (-K * Real.cos δϕ) δϕ :=
  (Real.hasDerivAt_sin δϕ).const_mul (-K)

/-- Necessary locking condition for the Adler equation: for $K > 0$, existence of any phase-locked
equilibrium implies $|\Delta| \le K$. -/
theorem abs_detuning_le_of_isPhaseLocked_adlerCoupling {Δ K δϕStar : ℝ}
    (hK : 0 < K) (hlock : IsPhaseLocked Δ (adlerCoupling K) δϕStar) :
    |Δ| ≤ K := by
  rw [isPhaseLocked_iff, adlerCoupling_def] at hlock
  have hΔ : Δ = K * Real.sin δϕStar := by linarith
  rw [hΔ, abs_mul, abs_of_pos hK]
  exact mul_le_of_le_one_right hK.le (Real.abs_sin_le_one δϕStar)

/-- For $K > 0$ and $|\Delta| \le K$, `Dynamics.adlerStablePhase Δ K` is a phase-locked
equilibrium of the Adler equation. -/
theorem isPhaseLocked_adlerStablePhase {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| ≤ K) :
    IsPhaseLocked Δ (adlerCoupling K) (adlerStablePhase Δ K) := by
  have hdiv : |Δ / K| ≤ 1 := by
    rw [abs_div, abs_of_pos hK]
    exact (div_le_one hK).mpr hΔ
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiv
  rw [isPhaseLocked_iff, adlerCoupling_def, adlerStablePhase_def, Real.sin_arcsin hlo hhi]
  field_simp [hK.ne']
  ring

/-- For $K > 0$ and $|\Delta| \le K$, `Dynamics.adlerUnstablePhase Δ K` is a phase-locked
equilibrium of the Adler equation. -/
theorem isPhaseLocked_adlerUnstablePhase {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| ≤ K) :
    IsPhaseLocked Δ (adlerCoupling K) (adlerUnstablePhase Δ K) := by
  have hdiv : |Δ / K| ≤ 1 := by
    rw [abs_div, abs_of_pos hK]
    exact (div_le_one hK).mpr hΔ
  obtain ⟨hlo, hhi⟩ := abs_le.mp hdiv
  rw [isPhaseLocked_iff, adlerCoupling_def, adlerUnstablePhase_def, Real.sin_pi_sub,
    Real.sin_arcsin hlo hhi]
  field_simp [hK.ne']
  ring

/-- Exact Adler locking tongue: for $K > 0$, the Adler equation admits a phase-locked equilibrium
if and only if $|\Delta| \le K$. -/
theorem exists_isPhaseLocked_adlerCoupling_iff {Δ K : ℝ} (hK : 0 < K) :
    (∃ δϕStar, IsPhaseLocked Δ (adlerCoupling K) δϕStar) ↔ |Δ| ≤ K :=
  ⟨fun ⟨_, hlock⟩ ↦ abs_detuning_le_of_isPhaseLocked_adlerCoupling hK hlock,
    fun hΔ ↦ ⟨adlerStablePhase Δ K, isPhaseLocked_adlerStablePhase hK hΔ⟩⟩

private lemma cos_arcsin_div_pos {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    0 < Real.cos (Real.arcsin (Δ / K)) := by
  rw [Real.cos_arcsin]
  refine Real.sqrt_pos.mpr ?_
  have hdiv : |Δ / K| < 1 := by
    rw [abs_div, abs_of_pos hK]
    exact (div_lt_one hK).mpr hΔ
  have hsq : (Δ / K) ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (Δ / K)]
  linarith

/-- For $K > 0$ and $|\Delta| < K$, `Dynamics.adlerStablePhase Δ K` is a linearly stable
phase-locked equilibrium of the Adler equation. -/
theorem isLinearlyStablePhaseLock_adlerStablePhase {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    IsLinearlyStablePhaseLock Δ (adlerCoupling K) (adlerStablePhase Δ K) := by
  refine ⟨isPhaseLocked_adlerStablePhase hK hΔ.le, -K * Real.cos (adlerStablePhase Δ K), ?_,
    hasDerivAt_adlerCoupling K (adlerStablePhase Δ K)⟩
  rw [adlerStablePhase_def]
  have hcos : 0 < Real.cos (Real.arcsin (Δ / K)) := cos_arcsin_div_pos hK hΔ
  nlinarith

/-- For $K > 0$ and $|\Delta| < K$, `Dynamics.adlerUnstablePhase Δ K` is not linearly stable. -/
theorem not_isLinearlyStablePhaseLock_adlerUnstablePhase {Δ K : ℝ} (hK : 0 < K) (hΔ : |Δ| < K) :
    ¬ IsLinearlyStablePhaseLock Δ (adlerCoupling K) (adlerUnstablePhase Δ K) := by
  rintro ⟨_, d, hd_neg, hd⟩
  have hderiv : d = -K * Real.cos (adlerUnstablePhase Δ K) :=
    hd.unique (hasDerivAt_adlerCoupling K (adlerUnstablePhase Δ K))
  have hcos : 0 < Real.cos (Real.arcsin (Δ / K)) := cos_arcsin_div_pos hK hΔ
  rw [adlerUnstablePhase_def, Real.cos_pi_sub] at hderiv
  nlinarith

/-- Non-vacuity witness: there exists a linearly stable phase-locked equilibrium (for the Adler
equation with $\Delta = 0$, $K = 1$, and $\delta\phi^* = 0$). -/
theorem exists_isLinearlyStablePhaseLock_witness :
    ∃ (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar : ℝ), IsLinearlyStablePhaseLock Δ Γ δϕStar :=
  ⟨0, adlerCoupling 1, adlerStablePhase 0 1,
    isLinearlyStablePhaseLock_adlerStablePhase (by norm_num) (by norm_num)⟩

/-- Non-tautology witness for `Dynamics.IsPhaseLocked`: outside the Adler locking tongue
($\Delta = 2$, $K = 1$), no phase difference is phase-locked. -/
theorem exists_not_isPhaseLocked_witness :
    ∃ (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar : ℝ), ¬ IsPhaseLocked Δ Γ δϕStar := by
  refine ⟨2, adlerCoupling 1, 0, fun hlock ↦ ?_⟩
  have hle := abs_detuning_le_of_isPhaseLocked_adlerCoupling (by norm_num) hlock
  norm_num at hle

/-- Separation witness between `Dynamics.IsPhaseLocked` and `Dynamics.IsLinearlyStablePhaseLock`:
at $\Delta = 0$ and $K = 1$, $\delta\phi^* = \pi$ is phase-locked but not linearly stable. -/
theorem exists_isPhaseLocked_not_isLinearlyStablePhaseLock_witness :
    ∃ (Δ : ℝ) (Γ : ℝ → ℝ) (δϕStar : ℝ),
      IsPhaseLocked Δ Γ δϕStar ∧ ¬ IsLinearlyStablePhaseLock Δ Γ δϕStar :=
  ⟨0, adlerCoupling 1, adlerUnstablePhase 0 1,
    isPhaseLocked_adlerUnstablePhase (by norm_num) (by norm_num),
    not_isLinearlyStablePhaseLock_adlerUnstablePhase (by norm_num) (by norm_num)⟩

end AdlerEquation

/-! ### Coupled oscillator network phase reduction -/

section CoupledNetwork

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Bivariate instantaneous network coupling
$\langle Z(\phi_i), H(\chi(\phi_i), \chi(\phi_j)) \rangle$ between two oscillators evaluated on a
limit cycle $\chi$ with phase sensitivity curve $Z$. -/
noncomputable def bivariateNetworkCoupling (Z χ : ℝ → E) (H : E → E → E) (ϕᵢ ϕⱼ : ℝ) : ℝ :=
  ⟪Z ϕᵢ, H (χ ϕᵢ) (χ ϕⱼ)⟫

theorem bivariateNetworkCoupling_def (Z χ : ℝ → E) (H : E → E → E) (ϕᵢ ϕⱼ : ℝ) :
    bivariateNetworkCoupling Z χ H ϕᵢ ϕⱼ = ⟪Z ϕᵢ, H (χ ϕᵢ) (χ ϕⱼ)⟫ :=
  rfl

@[simp]
theorem bivariateNetworkCoupling_zero_left (χ : ℝ → E) (H : E → E → E) (ϕᵢ ϕⱼ : ℝ) :
    bivariateNetworkCoupling (fun _ ↦ (0 : E)) χ H ϕᵢ ϕⱼ = 0 := by
  simp only [bivariateNetworkCoupling_def, inner_zero_left]

@[simp]
theorem bivariateNetworkCoupling_zero_right (Z χ : ℝ → E) (ϕᵢ ϕⱼ : ℝ) :
    bivariateNetworkCoupling Z χ (fun _ _ ↦ (0 : E)) ϕᵢ ϕⱼ = 0 := by
  simp only [bivariateNetworkCoupling_def, inner_zero_right]

/-- If $Z$ and $\chi$ are $2\pi$-periodic, then `Dynamics.bivariateNetworkCoupling` is jointly
$2\pi$-periodic along the diagonal. -/
theorem bivariateNetworkCoupling_add_two_pi {Z χ : ℝ → E} {H : E → E → E}
    (hZ : Function.Periodic Z (2 * Real.pi)) (hχ : Function.Periodic χ (2 * Real.pi))
    (ϕᵢ ϕⱼ : ℝ) :
    bivariateNetworkCoupling Z χ H (ϕᵢ + 2 * Real.pi) (ϕⱼ + 2 * Real.pi) =
      bivariateNetworkCoupling Z χ H ϕᵢ ϕⱼ := by
  simp only [bivariateNetworkCoupling_def, hZ ϕᵢ, hχ ϕᵢ, hχ ϕⱼ]

/-- Pairwise phase-averaged coupling function
$\Gamma(\delta\phi) = (2\pi)^{-1} \int_0^{2\pi}
  \langle Z(\theta), H(\chi(\theta), \chi(\theta + \delta\phi)) \rangle\,d\theta$
for two identical weakly coupled oscillators. -/
noncomputable def pairwisePhaseCoupling (Z χ : ℝ → E) (H : E → E → E) (δϕ : ℝ) : ℝ :=
  phaseAverage (fun θ ↦ ⟪Z θ, H (χ θ) (χ (θ + δϕ))⟫)

theorem pairwisePhaseCoupling_def (Z χ : ℝ → E) (H : E → E → E) (δϕ : ℝ) :
    pairwisePhaseCoupling Z χ H δϕ = phaseAverage (fun θ ↦ ⟪Z θ, H (χ θ) (χ (θ + δϕ))⟫) :=
  rfl

theorem pairwisePhaseCoupling_eq_phaseAverage_bivariate (Z χ : ℝ → E) (H : E → E → E) (δϕ : ℝ) :
    pairwisePhaseCoupling Z χ H δϕ =
      phaseAverage (fun θ ↦ bivariateNetworkCoupling Z χ H θ (θ + δϕ)) :=
  rfl

/-- If the limit-cycle parametrization $\chi$ is $2\pi$-periodic, then the pairwise phase-coupling
function $\Gamma$ is $2\pi$-periodic. -/
theorem periodic_pairwisePhaseCoupling (Z : ℝ → E) {χ : ℝ → E}
    (hχ : Function.Periodic χ (2 * Real.pi)) (H : E → E → E) :
    Function.Periodic (pairwisePhaseCoupling Z χ H) (2 * Real.pi) := by
  intro δϕ
  rw [pairwisePhaseCoupling_def, pairwisePhaseCoupling_def]
  congr 1
  funext θ
  rw [← add_assoc, hχ (θ + δϕ)]

/-- Diagonal shift reduction for coupled oscillators: for $2\pi$-periodic $Z$ and $\chi$, phase
averaging `Dynamics.bivariateNetworkCoupling Z χ H (θ + ψᵢ) (θ + ψⱼ)` reduces to the pairwise
phase-coupling function evaluated at the phase difference $\psi_j - \psi_i$. -/
theorem phaseAverage_bivariate_sub_eq_pairwisePhaseCoupling {Z χ : ℝ → E} {H : E → E → E}
    (hZ : Function.Periodic Z (2 * Real.pi)) (hχ : Function.Periodic χ (2 * Real.pi))
    (ψᵢ ψⱼ : ℝ) :
    phaseAverage (fun θ ↦ bivariateNetworkCoupling Z χ H (θ + ψᵢ) (θ + ψⱼ)) =
      pairwisePhaseCoupling Z χ H (ψⱼ - ψᵢ) := by
  rw [pairwisePhaseCoupling_eq_phaseAverage_bivariate]
  exact phaseAverage_bivariate_shift_eq (bivariateNetworkCoupling_add_two_pi hZ hχ) ψᵢ ψⱼ

/-- Time-to-phase averaging for a finite coupled oscillator network: for $\omega > 0$,
$T = 2\pi / \omega$, and $2\pi$-periodic $Z$ and $\chi$, averaging the weighted network coupling
sum at fast phases $\omega t + \psi_k$ over $[0, T]$ yields
$\sum_j A_{ij} \Gamma(\psi_j - \psi_i)$. -/
theorem periodAverage_networkSlowPhase_eq_pairwisePhaseCoupling
    {Z χ : ℝ → E} {H : E → E → E} {T w : ℝ} {N : ℕ}
    (hZ : Function.Periodic Z (2 * Real.pi)) (hχ : Function.Periodic χ (2 * Real.pi))
    (hw : 0 < w) (hT : T = 2 * Real.pi / w)
    (A : Fin N → Fin N → ℝ) (ψ : Fin N → ℝ) (i : Fin N)
    (hint : ∀ j : Fin N, IntervalIntegrable
      (fun t ↦ bivariateNetworkCoupling Z χ H (w * t + ψ i) (w * t + ψ j)) volume 0 T) :
    periodAverage T (fun t ↦
        ∑ j : Fin N, A i j * bivariateNetworkCoupling Z χ H (w * t + ψ i) (w * t + ψ j)) =
      ∑ j : Fin N, A i j * pairwisePhaseCoupling Z χ H (ψ j - ψ i) := by
  rw [periodAverage_sum (fun j _ ↦ (hint j).const_mul (A i j))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [periodAverage_smul,
    periodAverage_comp_mul_eq_phaseAverage hw hT
      (fun θ ↦ bivariateNetworkCoupling Z χ H (θ + ψ i) (θ + ψ j)),
    phaseAverage_bivariate_sub_eq_pairwisePhaseCoupling hZ hχ (ψ i) (ψ j)]

/-- Right-hand side $\omega + \sum_j A_{ij} \Gamma(\phi_j - \phi_i)$ of the phase-reduced
homogeneous oscillator network equations. -/
def averagedNetworkPhaseRHS (w : ℝ) {N : ℕ} (A : Fin N → Fin N → ℝ)
    (Γ : ℝ → ℝ) (ϕ : Fin N → ℝ) (i : Fin N) : ℝ :=
  w + ∑ j : Fin N, A i j * Γ (ϕ j - ϕ i)

theorem averagedNetworkPhaseRHS_def (w : ℝ) {N : ℕ} (A : Fin N → Fin N → ℝ)
    (Γ : ℝ → ℝ) (ϕ : Fin N → ℝ) (i : Fin N) :
    averagedNetworkPhaseRHS w A Γ ϕ i = w + ∑ j : Fin N, A i j * Γ (ϕ j - ϕ i) :=
  rfl

/-- Uniform phase translations leave `Dynamics.averagedNetworkPhaseRHS` invariant. -/
@[simp]
theorem averagedNetworkPhaseRHS_add_const (w : ℝ) {N : ℕ} (A : Fin N → Fin N → ℝ)
    (Γ : ℝ → ℝ) (ϕ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    averagedNetworkPhaseRHS w A Γ (fun j ↦ ϕ j + c) i =
      averagedNetworkPhaseRHS w A Γ ϕ i := by
  simp only [averagedNetworkPhaseRHS_def, add_sub_add_right_eq_sub]

/-- On a synchronized configuration $\phi_j = \psi$, `Dynamics.averagedNetworkPhaseRHS` evaluates
to $\omega + (\sum_j A_{ij}) \Gamma(0)$. -/
theorem averagedNetworkPhaseRHS_const (w : ℝ) {N : ℕ} (A : Fin N → Fin N → ℝ)
    (Γ : ℝ → ℝ) (ψ : ℝ) (i : Fin N) :
    averagedNetworkPhaseRHS w A Γ (fun _ ↦ ψ) i = w + (∑ j : Fin N, A i j) * Γ 0 := by
  simp only [averagedNetworkPhaseRHS_def, sub_self, Finset.sum_mul]

/-- Phase-averaged first-order natural frequency shift
$\delta\omega = (2\pi)^{-1} \int_0^{2\pi}
  \langle Z(\theta), \delta F(\chi(\theta)) \rangle\,d\theta$
induced by a vector-field heterogeneity $\delta F$. -/
noncomputable def heterogeneousFreqShift (Z χ : ℝ → E) (δF : E → E) : ℝ :=
  phaseAverage (fun θ ↦ ⟪Z θ, δF (χ θ)⟫)

theorem heterogeneousFreqShift_def (Z χ : ℝ → E) (δF : E → E) :
    heterogeneousFreqShift Z χ δF = phaseAverage (fun θ ↦ ⟪Z θ, δF (χ θ)⟫) :=
  rfl

@[simp]
theorem heterogeneousFreqShift_zero (Z χ : ℝ → E) :
    heterogeneousFreqShift Z χ (fun _ ↦ (0 : E)) = 0 := by
  simp only [heterogeneousFreqShift_def, inner_zero_right, phaseAverage_const]

@[simp]
theorem heterogeneousFreqShift_smul (Z χ : ℝ → E) (c : ℝ) (δF : E → E) :
    heterogeneousFreqShift Z χ (fun x ↦ c • δF x) = c * heterogeneousFreqShift Z χ δF := by
  simp only [heterogeneousFreqShift_def, inner_smul_right, phaseAverage_smul]

/-- Time-to-phase averaging of heterogeneous vector-field drift: for $\omega > 0$,
$T = 2\pi / \omega$, and $2\pi$-periodic $Z$ and $\chi$, the period average of
$\langle Z(\omega t + \psi), \delta F(\chi(\omega t + \psi)) \rangle$ over $[0, T]$ equals
`Dynamics.heterogeneousFreqShift Z χ δF` independently of the phase offset $\psi$. -/
theorem periodAverage_heterogeneousDrift_eq_heterogeneousFreqShift
    {Z χ : ℝ → E} {δF : E → E} {T w : ℝ}
    (hZ : Function.Periodic Z (2 * Real.pi)) (hχ : Function.Periodic χ (2 * Real.pi))
    (hw : 0 < w) (hT : T = 2 * Real.pi / w) (ψ : ℝ) :
    periodAverage T (fun t ↦ ⟪Z (w * t + ψ), δF (χ (w * t + ψ))⟫) =
      heterogeneousFreqShift Z χ δF := by
  have hper : Function.Periodic (fun θ ↦ ⟪Z θ, δF (χ θ)⟫) (2 * Real.pi) := fun θ ↦ by
    simp only [hZ θ, hχ θ]
  exact hper.periodAverage_comp_mul_add_eq_phaseAverage hw hT ψ

/-- Right-hand side $(\omega + \delta\omega_i) + \sum_j A_{ij} \Gamma(\phi_j - \phi_i)$ of the
phase-reduced heterogeneous oscillator network equations. -/
def averagedHeterogeneousNetworkPhaseRHS (w : ℝ) {N : ℕ} (δw : Fin N → ℝ)
    (A : Fin N → Fin N → ℝ) (Γ : ℝ → ℝ) (ϕ : Fin N → ℝ) (i : Fin N) : ℝ :=
  (w + δw i) + ∑ j : Fin N, A i j * Γ (ϕ j - ϕ i)

theorem averagedHeterogeneousNetworkPhaseRHS_def (w : ℝ) {N : ℕ} (δw : Fin N → ℝ)
    (A : Fin N → Fin N → ℝ) (Γ : ℝ → ℝ) (ϕ : Fin N → ℝ) (i : Fin N) :
    averagedHeterogeneousNetworkPhaseRHS w δw A Γ ϕ i =
      (w + δw i) + ∑ j : Fin N, A i j * Γ (ϕ j - ϕ i) :=
  rfl

@[simp]
theorem averagedHeterogeneousNetworkPhaseRHS_zero_shift (w : ℝ) {N : ℕ}
    (A : Fin N → Fin N → ℝ) (Γ : ℝ → ℝ) (ϕ : Fin N → ℝ) (i : Fin N) :
    averagedHeterogeneousNetworkPhaseRHS w (fun _ ↦ 0) A Γ ϕ i =
      averagedNetworkPhaseRHS w A Γ ϕ i := by
  simp only [averagedHeterogeneousNetworkPhaseRHS_def, averagedNetworkPhaseRHS_def, add_zero]

theorem averagedHeterogeneousNetworkPhaseRHS_eq_add (w : ℝ) {N : ℕ} (δw : Fin N → ℝ)
    (A : Fin N → Fin N → ℝ) (Γ : ℝ → ℝ) (ϕ : Fin N → ℝ) (i : Fin N) :
    averagedHeterogeneousNetworkPhaseRHS w δw A Γ ϕ i =
      δw i + averagedNetworkPhaseRHS w A Γ ϕ i := by
  rw [averagedHeterogeneousNetworkPhaseRHS_def, averagedNetworkPhaseRHS_def]
  ring

/-- Uniform phase translations leave `Dynamics.averagedHeterogeneousNetworkPhaseRHS` invariant. -/
@[simp]
theorem averagedHeterogeneousNetworkPhaseRHS_add_const (w : ℝ) {N : ℕ} (δw : Fin N → ℝ)
    (A : Fin N → Fin N → ℝ) (Γ : ℝ → ℝ) (ϕ : Fin N → ℝ) (c : ℝ) (i : Fin N) :
    averagedHeterogeneousNetworkPhaseRHS w δw A Γ (fun j ↦ ϕ j + c) i =
      averagedHeterogeneousNetworkPhaseRHS w δw A Γ ϕ i := by
  simp only [averagedHeterogeneousNetworkPhaseRHS_def, add_sub_add_right_eq_sub]

/-! ### Finite basis dictionary expansion -/

/-- Phase-coupling function $\sum_{k=0}^{M-1} a_k f_k(\phi)$ represented in a finite basis
dictionary $\{f_k\}_{k < M}$. -/
def basisPhaseCoupling {M : ℕ} (a : Fin M → ℝ) (f : Fin M → ℝ → ℝ) (ϕ : ℝ) : ℝ :=
  ∑ k : Fin M, a k * f k ϕ

theorem basisPhaseCoupling_def {M : ℕ} (a : Fin M → ℝ) (f : Fin M → ℝ → ℝ) (ϕ : ℝ) :
    basisPhaseCoupling a f ϕ = ∑ k : Fin M, a k * f k ϕ :=
  rfl

@[simp]
theorem basisPhaseCoupling_zero_coeff {M : ℕ} (f : Fin M → ℝ → ℝ) (ϕ : ℝ) :
    basisPhaseCoupling (fun _ : Fin M ↦ (0 : ℝ)) f ϕ = 0 := by
  simp only [basisPhaseCoupling_def, zero_mul, Finset.sum_const_zero]

/-- If every basis function $f_k$ is $T$-periodic, then their linear combination
`Dynamics.basisPhaseCoupling a f` is $T$-periodic. -/
theorem periodic_basisPhaseCoupling {M : ℕ} {T : ℝ} (a : Fin M → ℝ) {f : Fin M → ℝ → ℝ}
    (hf : ∀ k : Fin M, Function.Periodic (f k) T) :
    Function.Periodic (basisPhaseCoupling a f) T := by
  intro ϕ
  simp only [basisPhaseCoupling_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hf k ϕ]

/-- Linearity of `Dynamics.pairwisePhaseCoupling` with respect to finite dictionary expansions of
the interaction kernel: a weighted sum $H(x, y) = \sum_{k=0}^{M-1} a_k H_k(x, y)$ maps to the
basis expansion `Dynamics.basisPhaseCoupling` of the component pairwise phase-coupling functions. -/
theorem pairwisePhaseCoupling_sum_basis {M : ℕ} {Z χ : ℝ → E}
    (a : Fin M → ℝ) (Hk : Fin M → E → E → E) (δϕ : ℝ)
    (hint : ∀ k : Fin M, IntervalIntegrable
      (fun θ ↦ ⟪Z θ, Hk k (χ θ) (χ (θ + δϕ))⟫) volume 0 (2 * Real.pi)) :
    pairwisePhaseCoupling Z χ (fun x y ↦ ∑ k : Fin M, a k • Hk k x y) δϕ =
      basisPhaseCoupling a (fun k ↦ pairwisePhaseCoupling Z χ (Hk k)) δϕ := by
  rw [pairwisePhaseCoupling_def, basisPhaseCoupling_def]
  have hfun : (fun θ ↦ ⟪Z θ, ∑ k : Fin M, a k • Hk k (χ θ) (χ (θ + δϕ))⟫) =
      fun θ ↦ ∑ k : Fin M, a k * ⟪Z θ, Hk k (χ θ) (χ (θ + δϕ))⟫ := by
    funext θ
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_right]
  rw [hfun, phaseAverage_sum (fun k _ ↦ (hint k).const_mul (a k))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [phaseAverage_smul, pairwisePhaseCoupling_def]

end CoupledNetwork

/-! ### Harmonic diffusive-coupling witness -/

section HarmonicWitness

private lemma phaseAverage_sin_mul_cos :
    phaseAverage (fun θ ↦ Real.sin θ * Real.cos θ) = 0 := by
  rw [phaseAverage_def]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (Real.sin s * Real.sin s))
        (Real.sin θ * Real.cos θ) θ := by
    intro θ _
    have h1 := ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)).const_mul (1 / 2 : ℝ)
    refine h1.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun θ ↦ Real.sin θ * Real.cos θ) volume 0 (2 * Real.pi) :=
    (Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_self]

/-- Domain-authentic witness on $\mathbb{R}$: for a harmonic oscillator with phase sensitivity
$Z(\theta) = -\sin\theta$, limit-cycle coordinate $\chi(\theta) = \cos\theta$, and diffusive
coupling $H(x, y) = y - x$, the pairwise phase-coupling function equals the Kuramoto sinusoidal
coupling $\frac{1}{2} \sin(\delta\phi)$. -/
theorem pairwisePhaseCoupling_harmonic_diffusive (δϕ : ℝ) :
    pairwisePhaseCoupling (fun θ ↦ -Real.sin θ) Real.cos (fun x y ↦ y - x) δϕ =
      (1 / 2 : ℝ) * Real.sin δϕ := by
  rw [pairwisePhaseCoupling_def]
  have hfun : (fun θ ↦ ⟪-Real.sin θ, Real.cos (θ + δϕ) - Real.cos θ⟫) =
      fun θ ↦ (1 - Real.cos δϕ) * (Real.sin θ * Real.cos θ) +
        Real.sin δϕ * Real.sin θ ^ 2 := by
    funext θ
    rw [RCLike.inner_apply, conj_trivial, Real.cos_add]
    ring
  have h1 : IntervalIntegrable (fun θ ↦ (1 - Real.cos δϕ) * (Real.sin θ * Real.cos θ))
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ ↦ Real.sin δϕ * Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  rw [hfun, phaseAverage_add h1 h2, phaseAverage_smul, phaseAverage_smul,
    phaseAverage_sin_mul_cos, phaseAverage_sq_sin]
  ring

end HarmonicWitness

end Dynamics
