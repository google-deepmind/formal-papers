/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.PhaseReduction.Isochrons
public import PaperLib.Dynamics.PhaseReduction.PeriodicAverage
public import PaperLib.Dynamics.PhaseReduction.PhaseLocking
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact

/-!
# Delayed Phase Reduction, Orbit Time-Rescaling, and Malkin Adjoint Duality

This module formalizes the foundational phase-reduction and Fredholm-solvability machinery for
weakly coupled limit-cycle oscillators interacting with time delays, covering:

1. **Heterogeneous delayed phase-interaction functions & regularity**:
   `Dynamics.heteroPairwisePhaseCoupling` averaging
   $\langle Z_1(\theta), G_1(\chi_1(\theta), \chi_2(\theta + \psi)) \rangle$ over $[0, 2\pi]$,
   reduction to `Dynamics.pairwisePhaseCoupling` on identical oscillators, $2\pi$-periodicity
   (`Dynamics.periodic_heteroPairwisePhaseCoupling`), Leibniz differentiation under the integral
   sign (`Dynamics.hasDerivAt_heteroPairwisePhaseCoupling`), $C^n$ parametric regularity including
   $n = \infty$ (`Dynamics.contDiff_heteroPairwisePhaseCoupling`), and the delayed coupled
   oscillator solution predicate `Dynamics.IsDelayedCoupledOscillatorSol`.
2. **Orbit time-rescaling, Malkin adjoint duality, and Fredholm solvability**:
   `Dynamics.rescaledPeriodicOrbit` ($\gamma(s) = \chi(s / \Omega)$) with $2\pi$-periodicity and
   chain-rule derivative (`Dynamics.periodic_rescaledPeriodicOrbit`,
   `Dynamics.hasDerivAt_rescaledPeriodicOrbit`), the linearized periodic variational operator
   `Dynamics.periodicVariationalOp` and formal $L^2$ adjoint `Dynamics.periodicAdjointOp` on real
   Hilbert spaces, integration-by-parts duality
   (`Dynamics.integral_inner_periodicVariationalOp_eq`), Fredholm orthogonality necessity
   (`Dynamics.integral_inner_eq_zero_of_periodicVariationalOp_eq`), Malkin normalization
   (`Dynamics.inner_grad_field_eq_of_phase_linear`), and rescaled-orbit phase-drift extraction
   (`Dynamics.phaseDrift_eq_of_rescaled_orthogonality`).

## Main declarations

- `Dynamics.heteroPairwisePhaseCoupling`, `Dynamics.periodic_heteroPairwisePhaseCoupling`,
  `Dynamics.hasDerivAt_heteroPairwisePhaseCoupling`,
  `Dynamics.contDiff_heteroPairwisePhaseCoupling`, `Dynamics.IsDelayedCoupledOscillatorSol`,
  `Dynamics.hasDerivAt_phase_of_delayedCoupledOscillatorSol`
- `Dynamics.rescaledPeriodicOrbit`, `Dynamics.periodic_rescaledPeriodicOrbit`,
  `Dynamics.hasDerivAt_rescaledPeriodicOrbit`, `Dynamics.periodicVariationalOp`,
  `Dynamics.periodicAdjointOp`, `Dynamics.integral_inner_periodicVariationalOp_eq`,
  `Dynamics.integral_inner_eq_zero_of_periodicVariationalOp_eq`,
  `Dynamics.inner_grad_field_eq_of_phase_linear`, `Dynamics.rescaled_normalization_eq_deriv`,
  `Dynamics.phaseDrift_eq_of_rescaled_orthogonality`

- `Dynamics.heteroPairwisePhaseCoupling`,
  `Dynamics.hasDerivAt_heteroPairwisePhaseCoupling`,
  `Dynamics.contDiff_heteroPairwisePhaseCoupling`,
  `Dynamics.hasDerivAt_phase_of_delayedCoupledOscillatorSol`, `Dynamics.rescaledPeriodicOrbit`,
  `Dynamics.periodicVariationalOp`, `Dynamics.periodicAdjointOp`,
  `Dynamics.integral_inner_periodicVariationalOp_eq`,
  `Dynamics.integral_inner_eq_zero_of_periodicVariationalOp_eq`,
  `Dynamics.inner_grad_field_eq_of_phase_linear`, `Dynamics.rescaled_normalization_eq_deriv`,
  `Dynamics.phaseDrift_eq_of_rescaled_orthogonality`.

## References

* Isam Al-Darabsah, Sue Ann Campbell, *A Phase Model with Large Time Delayed Coupling*,
  arXiv:1910.03435 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace

namespace Dynamics

/-! ### Delayed phase-interaction functions and regularity -/

section PhaseInteraction

section Basic

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]

/-- Heterogeneous delayed phase-interaction function
$H_1(\psi) = (2\pi)^{-1} \int_0^{2\pi}
  \langle Z_1(\theta), G_1(\chi_1(\theta), \chi_2(\theta + \psi)) \rangle\,d\theta$
averaging the inner product of oscillator 1's phase sensitivity curve with its coupling response
to oscillator 2 at phase lag $\psi$. -/
noncomputable def heteroPairwisePhaseCoupling (Z₁ : ℝ → E₁) (χ₁ : ℝ → E₁)
    (χ₂ : ℝ → E₂) (G₁ : E₁ → E₂ → E₁) (ψ : ℝ) : ℝ :=
  phaseAverage (fun θ ↦ ⟪Z₁ θ, G₁ (χ₁ θ) (χ₂ (θ + ψ))⟫)

theorem heteroPairwisePhaseCoupling_def (Z₁ : ℝ → E₁) (χ₁ : ℝ → E₁)
    (χ₂ : ℝ → E₂) (G₁ : E₁ → E₂ → E₁) (ψ : ℝ) :
    heteroPairwisePhaseCoupling Z₁ χ₁ χ₂ G₁ ψ =
      phaseAverage (fun θ ↦ ⟪Z₁ θ, G₁ (χ₁ θ) (χ₂ (θ + ψ))⟫) :=
  rfl

@[simp, grind =]
theorem heteroPairwisePhaseCoupling_apply (Z₁ : ℝ → E₁) (χ₁ : ℝ → E₁)
    (χ₂ : ℝ → E₂) (G₁ : E₁ → E₂ → E₁) (ψ : ℝ) :
    heteroPairwisePhaseCoupling Z₁ χ₁ χ₂ G₁ ψ =
      phaseAverage (fun θ ↦ ⟪Z₁ θ, G₁ (χ₁ θ) (χ₂ (θ + ψ))⟫) :=
  rfl

/-- On identical state spaces and limit cycles, `Dynamics.heteroPairwisePhaseCoupling` reduces
definitionally to `Dynamics.pairwisePhaseCoupling`. -/
theorem heteroPairwisePhaseCoupling_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (Z χ : ℝ → E) (G : E → E → E) (ψ : ℝ) :
    heteroPairwisePhaseCoupling Z χ χ G ψ = pairwisePhaseCoupling Z χ G ψ :=
  rfl

/-- When the second oscillator's limit-cycle parametrization $\chi_2$ is $2\pi$-periodic, the
heterogeneous delayed phase-interaction function `Dynamics.heteroPairwisePhaseCoupling` is
$2\pi$-periodic in the phase lag $\psi$. -/
theorem periodic_heteroPairwisePhaseCoupling (Z₁ χ₁ : ℝ → E₁) {χ₂ : ℝ → E₂}
    (hχ₂ : Function.Periodic χ₂ (2 * Real.pi)) (G₁ : E₁ → E₂ → E₁) :
    Function.Periodic (heteroPairwisePhaseCoupling Z₁ χ₁ χ₂ G₁) (2 * Real.pi) := by
  intro ψ
  rw [heteroPairwisePhaseCoupling_def, heteroPairwisePhaseCoupling_def]
  congr 1
  funext θ
  rw [← add_assoc, hχ₂ (θ + ψ)]

end Basic

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

private theorem contDiff_heteroIntegrand {n : WithTop ℕ∞}
    {Z₁ χ₁ : ℝ → E₁} {χ₂ : ℝ → E₂} {G₁ : E₁ → E₂ → E₁}
    (hZ₁ : ContDiff ℝ n Z₁) (hχ₁ : ContDiff ℝ n χ₁) (hχ₂ : ContDiff ℝ n χ₂)
    (hG₁ : ContDiff ℝ n (Function.uncurry G₁)) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ ⟪Z₁ p.2, G₁ (χ₁ p.2) (χ₂ (p.2 + p.1))⟫) := by
  have h1 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ Z₁ p.2) := hZ₁.comp contDiff_snd
  have h2 : ContDiff ℝ n (fun p : ℝ × ℝ ↦ (χ₁ p.2, χ₂ (p.2 + p.1))) :=
    (hχ₁.comp contDiff_snd).prodMk (hχ₂.comp (contDiff_snd.add contDiff_fst))
  exact h1.inner ℝ (hG₁.comp h2)

/-- Differentiation under the integral sign for `Dynamics.heteroPairwisePhaseCoupling`: if
$Z_1, \chi_1, \chi_2$, and $(x, y) \mapsto G_1(x, y)$ are $C^1$, then
`Dynamics.heteroPairwisePhaseCoupling Z₁ χ₁ χ₂ G₁` is differentiable at every $\psi \in \mathbb{R}$
with derivative given by the phase average of
$\langle Z_1(\theta),
  D_2 G_1(\chi_1(\theta), \chi_2(\theta + \psi)) \chi_2'(\theta + \psi) \rangle$.
-/
theorem hasDerivAt_heteroPairwisePhaseCoupling
    {Z₁ χ₁ : ℝ → E₁} {χ₂ : ℝ → E₂} {G₁ : E₁ → E₂ → E₁}
    (hZ₁ : ContDiff ℝ 1 Z₁) (hχ₁ : ContDiff ℝ 1 χ₁) (hχ₂ : ContDiff ℝ 1 χ₂)
    (hG₁ : ContDiff ℝ 1 (Function.uncurry G₁)) (ψ : ℝ) :
    HasDerivAt (heteroPairwisePhaseCoupling Z₁ χ₁ χ₂ G₁)
      (phaseAverage (fun θ ↦
        ⟪Z₁ θ, fderiv ℝ (G₁ (χ₁ θ)) (χ₂ (θ + ψ)) (deriv χ₂ (θ + ψ))⟫)) ψ := by
  let Φ : ℝ × ℝ → ℝ := fun p ↦ ⟪Z₁ p.2, G₁ (χ₁ p.2) (χ₂ (p.2 + p.1))⟫
  have hΦ : ContDiff ℝ 1 Φ := contDiff_heteroIntegrand hZ₁ hχ₁ hχ₂ hG₁
  obtain ⟨_, hint⟩ := TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
    hΦ.contDiffOn (Set.subset_univ ({ψ} ×ˢ Set.uIcc 0 (2 * Real.pi)))
  have hpart : ∀ θ : ℝ, fderiv ℝ Φ (ψ, θ) (1, 0) =
      ⟪Z₁ θ, fderiv ℝ (G₁ (χ₁ θ)) (χ₂ (θ + ψ)) (deriv χ₂ (θ + ψ))⟫ := by
    intro θ
    have hΦ_at : HasDerivAt (fun x : ℝ ↦ Φ (x, θ)) (fderiv ℝ Φ (ψ, θ) (1, 0)) ψ := by
      have hfd := (hΦ.differentiable one_ne_zero (ψ, θ)).hasFDerivAt
      have h1 := (hasDerivAt_id ψ).hasFDerivAt.prodMk (hasDerivAt_const ψ θ).hasFDerivAt
      simpa [Function.comp_def] using (hfd.comp ψ h1).hasDerivAt
    have hG_at : DifferentiableAt ℝ (G₁ (χ₁ θ)) (χ₂ (θ + ψ)) := by
      have hG_diff := hG₁.differentiable one_ne_zero
      exact (hG_diff.comp (differentiable_const (χ₁ θ) |>.prodMk differentiable_id))
        (χ₂ (θ + ψ))
    have hχ₂_at : HasDerivAt (fun x : ℝ ↦ χ₂ (θ + x)) (deriv χ₂ (θ + ψ)) ψ := by
      have hd := ((hχ₂.differentiable one_ne_zero) (θ + ψ)).hasDerivAt
      have hadd : HasDerivAt (fun x : ℝ ↦ θ + x) 1 ψ := by
        simpa using (hasDerivAt_id ψ).const_add θ
      simpa [Function.comp_def] using hd.scomp ψ hadd
    have hcomp : HasDerivAt (fun x : ℝ ↦ Φ (x, θ))
        ⟪Z₁ θ, fderiv ℝ (G₁ (χ₁ θ)) (χ₂ (θ + ψ)) (deriv χ₂ (θ + ψ))⟫ ψ := by
      have h1 := hG_at.hasFDerivAt.comp_hasDerivAt ψ hχ₂_at
      simpa [Φ] using (hasDerivAt_const ψ (Z₁ θ)).inner ℝ h1
    exact hΦ_at.unique hcomp
  have hint_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), fderiv ℝ Φ (ψ, θ) (1, 0)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ⟪Z₁ θ, fderiv ℝ (G₁ (χ₁ θ)) (χ₂ (θ + ψ)) (deriv χ₂ (θ + ψ))⟫ :=
    intervalIntegral.integral_congr fun θ _ ↦ hpart θ
  rw [hint_eq] at hint
  have hmul := hint.const_mul (2 * Real.pi)⁻¹
  change HasDerivAt (heteroPairwisePhaseCoupling Z₁ χ₁ χ₂ G₁)
    (phaseAverage (fun θ ↦
      ⟪Z₁ θ, fderiv ℝ (G₁ (χ₁ θ)) (χ₂ (θ + ψ)) (deriv χ₂ (θ + ψ))⟫)) ψ at hmul
  exact hmul

/-- Differentiation under the integral sign for `Dynamics.pairwisePhaseCoupling`. -/
theorem hasDerivAt_pairwisePhaseCoupling
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z χ : ℝ → E} {G : E → E → E}
    (hZ : ContDiff ℝ 1 Z) (hχ : ContDiff ℝ 1 χ)
    (hG : ContDiff ℝ 1 (Function.uncurry G)) (ψ : ℝ) :
    HasDerivAt (pairwisePhaseCoupling Z χ G)
      (phaseAverage (fun θ ↦
        ⟪Z θ, fderiv ℝ (G (χ θ)) (χ (θ + ψ)) (deriv χ (θ + ψ))⟫)) ψ :=
  hasDerivAt_heteroPairwisePhaseCoupling hZ hχ hχ hG ψ

/-- Higher-order smoothness ($C^n$, including $n = \infty$) under the integral sign for
`Dynamics.heteroPairwisePhaseCoupling`. -/
theorem contDiff_heteroPairwisePhaseCoupling {n : ℕ∞}
    {Z₁ χ₁ : ℝ → E₁} {χ₂ : ℝ → E₂} {G₁ : E₁ → E₂ → E₁}
    (hZ₁ : ContDiff ℝ n Z₁) (hχ₁ : ContDiff ℝ n χ₁) (hχ₂ : ContDiff ℝ n χ₂)
    (hG₁ : ContDiff ℝ n (Function.uncurry G₁)) :
    ContDiff ℝ n (heteroPairwisePhaseCoupling Z₁ χ₁ χ₂ G₁) := by
  let α := Set.Icc (0 : ℝ) (2 * Real.pi)
  have : CompactSpace α := isCompact_iff_compactSpace.mp isCompact_Icc
  let μ : Measure α := Measure.comap Subtype.val volume
  have hemb : MeasurableEmbedding (Subtype.val : α → ℝ) :=
    MeasurableEmbedding.subtypeVal measurableSet_Icc
  have hμ_fin : IsFiniteMeasure μ := by
    constructor
    have huniv : (Set.univ : Set α) = Subtype.val ⁻¹' α := by
      ext x
      simp [α]
    have himg : Subtype.val '' (Subtype.val ⁻¹' α) = α :=
      (Subtype.coe_image_subset α _).antisymm fun x hx ↦ ⟨⟨x, hx⟩, hx, rfl⟩
    rw [huniv, hemb.comap_apply, himg, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top
  let g : α → ℝ := fun _ ↦ (2 * Real.pi)⁻¹
  have hg : Integrable g μ := integrable_const _
  let Φ : ℝ × ℝ → ℝ := fun p ↦ ⟪Z₁ p.2, G₁ (χ₁ p.2) (χ₂ (p.2 + p.1))⟫
  have hΦ : ContDiffOn ℝ n Φ Set.univ :=
    (contDiff_heteroIntegrand hZ₁ hχ₁ hχ₂ hG₁).contDiffOn
  have hcd := TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := μ) (g := g)
    (ι := Subtype.val) (W := Set.univ) (U := Set.univ) hg continuous_subtypeVal isOpen_univ
    hΦ (fun _ _ _ ↦ Set.mem_univ _)
  rw [← contDiffOn_univ]
  refine hcd.congr fun ψ _ ↦ ?_
  simp only [g, smul_eq_mul, integral_const_mul, heteroPairwisePhaseCoupling_apply,
    phaseAverage_def]
  congr 1
  have hmeas : volume.restrict α = Measure.map Subtype.val μ := by
    convert (hemb.map_comap volume).symm
    simp
  have hsub : (∫ y : α, Φ (ψ, y.val) ∂μ) = ∫ θ in α, Φ (ψ, θ) := by
    rw [hmeas, hemb.integral_map]
  rw [hsub, MeasureTheory.integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le Real.two_pi_pos.le]

/-- Higher-order smoothness ($C^n$, including $n = \infty$) under the integral sign for
`Dynamics.pairwisePhaseCoupling`. -/
theorem contDiff_pairwisePhaseCoupling {n : ℕ∞}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Z χ : ℝ → E} {G : E → E → E}
    (hZ : ContDiff ℝ n Z) (hχ : ContDiff ℝ n χ)
    (hG : ContDiff ℝ n (Function.uncurry G)) :
    ContDiff ℝ n (pairwisePhaseCoupling Z χ G) :=
  contDiff_heteroPairwisePhaseCoupling hZ hχ hχ hG

/-- Solution predicate for two weakly coupled oscillators on normed/Hilbert spaces interacting
across a transmission delay $\tau$:
$\dot{x}_1(t) = F_1(x_1(t)) + \varepsilon G_1(x_1(t), x_2(t - \tau))$ and
$\dot{x}_2(t) = F_2(x_2(t)) + \varepsilon G_2(x_2(t), x_1(t - \tau))$ for all $t \in \mathbb{R}$.
-/
def IsDelayedCoupledOscillatorSol
    (F₁ : E₁ → E₁) (F₂ : E₂ → E₂)
    (G₁ : E₁ → E₂ → E₁) (G₂ : E₂ → E₁ → E₂)
    (ε τ : ℝ) (x₁ : ℝ → E₁) (x₂ : ℝ → E₂) : Prop :=
  ∀ t : ℝ,
    HasDerivAt x₁ (F₁ (x₁ t) + ε • G₁ (x₁ t) (x₂ (t - τ))) t ∧
    HasDerivAt x₂ (F₂ (x₂ t) + ε • G₂ (x₂ t) (x₁ (t - τ))) t

theorem isDelayedCoupledOscillatorSol_def
    (F₁ : E₁ → E₁) (F₂ : E₂ → E₂)
    (G₁ : E₁ → E₂ → E₁) (G₂ : E₂ → E₁ → E₂)
    (ε τ : ℝ) (x₁ : ℝ → E₁) (x₂ : ℝ → E₂) :
    IsDelayedCoupledOscillatorSol F₁ F₂ G₁ G₂ ε τ x₁ x₂ =
      (∀ t : ℝ,
        HasDerivAt x₁ (F₁ (x₁ t) + ε • G₁ (x₁ t) (x₂ (t - τ))) t ∧
        HasDerivAt x₂ (F₂ (x₂ t) + ε • G₂ (x₂ t) (x₁ (t - τ))) t) :=
  rfl

@[simp, grind =]
theorem isDelayedCoupledOscillatorSol_iff
    (F₁ : E₁ → E₁) (F₂ : E₂ → E₂)
    (G₁ : E₁ → E₂ → E₁) (G₂ : E₂ → E₁ → E₂)
    (ε τ : ℝ) (x₁ : ℝ → E₁) (x₂ : ℝ → E₂) :
    IsDelayedCoupledOscillatorSol F₁ F₂ G₁ G₂ ε τ x₁ x₂ ↔
      ∀ t : ℝ,
        HasDerivAt x₁ (F₁ (x₁ t) + ε • G₁ (x₁ t) (x₂ (t - τ))) t ∧
        HasDerivAt x₂ (F₂ (x₂ t) + ε • G₂ (x₂ t) (x₁ (t - τ))) t :=
  Iff.rfl

/-- First-order chain-rule phase evolution along a delayed coupled oscillator trajectory
`Dynamics.IsDelayedCoupledOscillatorSol`: if $\phi_j$ has gradient $g_j$ at $x_j(t)$ satisfying
the Malkin normalization $\langle g_j, F_j(x_j(t)) \rangle = \omega_j$, then
$\theta_1(s) = \phi_1(x_1(s))$ has derivative
$\omega_1 + \varepsilon \langle g_1, G_1(x_1(t), x_2(t - \tau)) \rangle$ and
$\theta_2(s) = \phi_2(x_2(s))$ has derivative
$\omega_2 + \varepsilon \langle g_2, G_2(x_2(t), x_1(t - \tau)) \rangle$ at $t$. -/
theorem hasDerivAt_phase_of_delayedCoupledOscillatorSol
    [CompleteSpace E₁] [CompleteSpace E₂]
    {F₁ : E₁ → E₁} {F₂ : E₂ → E₂}
    {G₁ : E₁ → E₂ → E₁} {G₂ : E₂ → E₁ → E₂}
    {ε τ t ω₁ ω₂ : ℝ} {x₁ : ℝ → E₁} {x₂ : ℝ → E₂}
    {ϕ₁ : E₁ → ℝ} {ϕ₂ : E₂ → ℝ} {g₁ : E₁} {g₂ : E₂}
    (hsol : IsDelayedCoupledOscillatorSol F₁ F₂ G₁ G₂ ε τ x₁ x₂)
    (hϕ₁ : HasGradientAt ϕ₁ g₁ (x₁ t)) (hω₁ : ⟪g₁, F₁ (x₁ t)⟫ = ω₁)
    (hϕ₂ : HasGradientAt ϕ₂ g₂ (x₂ t)) (hω₂ : ⟪g₂, F₂ (x₂ t)⟫ = ω₂) :
    HasDerivAt (fun s ↦ ϕ₁ (x₁ s)) (ω₁ + ε * ⟪g₁, G₁ (x₁ t) (x₂ (t - τ))⟫) t ∧
    HasDerivAt (fun s ↦ ϕ₂ (x₂ s)) (ω₂ + ε * ⟪g₂, G₂ (x₂ t) (x₁ (t - τ))⟫) t := by
  obtain ⟨hx₁, hx₂⟩ := hsol t
  have h1 := hx₁.phase_of_perturbed_gradient (P := fun x s ↦ ε • G₁ x (x₂ (s - τ))) hϕ₁ hω₁
  have h2 := hx₂.phase_of_perturbed_gradient (P := fun x s ↦ ε • G₂ x (x₁ (s - τ))) hϕ₂ hω₂
  rw [inner_smul_right] at h1 h2
  exact ⟨h1, h2⟩

end PhaseInteraction

/-! ### Periodic orbit time-rescaling, Malkin adjoint duality, and Fredholm solvability -/

section MalkinFredholm

/-- Time-rescaled periodic orbit $\gamma(s) = \chi(s / \Omega)$ converting a
$(2\pi / \Omega)$-periodic trajectory $\chi$ into a $2\pi$-periodic trajectory. -/
noncomputable def rescaledPeriodicOrbit {E : Type*} (χ : ℝ → E) (Ω : ℝ) (s : ℝ) : E :=
  χ (s / Ω)

theorem rescaledPeriodicOrbit_def {E : Type*} (χ : ℝ → E) (Ω : ℝ) (s : ℝ) :
    rescaledPeriodicOrbit χ Ω s = χ (s / Ω) :=
  rfl

@[simp, grind =]
theorem rescaledPeriodicOrbit_apply {E : Type*} (χ : ℝ → E) (Ω : ℝ) (s : ℝ) :
    rescaledPeriodicOrbit χ Ω s = χ (s / Ω) :=
  rfl

/-- If $0 < \Omega$ and $\chi$ is $(2\pi / \Omega)$-periodic, then
`Dynamics.rescaledPeriodicOrbit χ Ω` is $2\pi$-periodic. -/
theorem periodic_rescaledPeriodicOrbit {E : Type*} {χ : ℝ → E} {Ω : ℝ}
    (hΩ : 0 < Ω) (hχ : Function.Periodic χ (2 * Real.pi / Ω)) :
    Function.Periodic (rescaledPeriodicOrbit χ Ω) (2 * Real.pi) := by
  intro s
  have hdiv : (s + 2 * Real.pi) / Ω = s / Ω + 2 * Real.pi / Ω := by
    field_simp [hΩ.ne']
  simp only [rescaledPeriodicOrbit_apply, hdiv, hχ (s / Ω)]

/-- Differentiation rule for `Dynamics.rescaledPeriodicOrbit`: if $\Omega \neq 0$ and
$\chi'(s / \Omega) = F(\chi(s / \Omega))$, then $\gamma'(s) = \Omega^{-1} \cdot F(\gamma(s))$. -/
theorem hasDerivAt_rescaledPeriodicOrbit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {χ : ℝ → E} {Ω s : ℝ} (hΩ : Ω ≠ 0)
    (hχ : HasDerivAt χ (F (χ (s / Ω))) (s / Ω)) :
    HasDerivAt (rescaledPeriodicOrbit χ Ω) ((1 / Ω) • F (rescaledPeriodicOrbit χ Ω s)) s := by
  have hdiv : HasDerivAt (fun x : ℝ ↦ x / Ω) (1 / Ω) s := by
    simpa [one_div] using (hasDerivAt_id s).div_const Ω
  have hdiv_eq : (fun x : ℝ ↦ x / Ω) = fun x : ℝ ↦ Ω⁻¹ * x := by
    ext x
    field_simp [hΩ]
  have hcomp := hχ.scomp s hdiv
  change HasDerivAt (rescaledPeriodicOrbit χ Ω)
    ((1 / Ω) • F (rescaledPeriodicOrbit χ Ω s)) s at hcomp
  exact hcomp

/-- Linearized periodic variational operator $(\mathcal{L} v)(t) = \dot{v}(t) - DF(\chi(t)) v(t)$
along a trajectory $\chi$ of $\dot{x} = F(x)$. -/
noncomputable def periodicVariationalOp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (χ v : ℝ → E) (t : ℝ) : E :=
  deriv v t - fderiv ℝ F (χ t) (v t)

theorem periodicVariationalOp_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (χ v : ℝ → E) (t : ℝ) :
    periodicVariationalOp F χ v t = deriv v t - fderiv ℝ F (χ t) (v t) :=
  rfl

@[simp, grind =]
theorem periodicVariationalOp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → E) (χ v : ℝ → E) (t : ℝ) :
    periodicVariationalOp F χ v t = deriv v t - fderiv ℝ F (χ t) (v t) :=
  rfl

/-- Formal $L^2$ adjoint operator $(\mathcal{L}^* Z)(t) = -\dot{Z}(t) - DF(\chi(t))^* Z(t)$
of `Dynamics.periodicVariationalOp` on a real Hilbert space. -/
noncomputable def periodicAdjointOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → E) (χ Z : ℝ → E) (t : ℝ) : E :=
  -deriv Z t - (fderiv ℝ F (χ t)).adjoint (Z t)

theorem periodicAdjointOp_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → E) (χ Z : ℝ → E) (t : ℝ) :
    periodicAdjointOp F χ Z t = -deriv Z t - (fderiv ℝ F (χ t)).adjoint (Z t) :=
  rfl

@[simp, grind =]
theorem periodicAdjointOp_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (F : E → E) (χ Z : ℝ → E) (t : ℝ) :
    periodicAdjointOp F χ Z t = -deriv Z t - (fderiv ℝ F (χ t)).adjoint (Z t) :=
  rfl

/-- Integration-by-parts duality on $[0, T]$ for $C^1$ $T$-periodic functions $v, Z$:
$\int_0^T \langle Z(t), \mathcal{L} v(t) \rangle\,dt =
 \int_0^T \langle \mathcal{L}^* Z(t), v(t) \rangle\,dt$. -/
theorem integral_inner_periodicVariationalOp_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → E} {χ v Z : ℝ → E} {T : ℝ}
    (hv_c1 : ContDiff ℝ 1 v) (hv_per : Function.Periodic v T)
    (hZ_c1 : ContDiff ℝ 1 Z) (hZ_per : Function.Periodic Z T)
    (hDF : Continuous (fun t ↦ fderiv ℝ F (χ t))) :
    ∫ t in (0 : ℝ)..T, ⟪Z t, periodicVariationalOp F χ v t⟫ =
      ∫ t in (0 : ℝ)..T, ⟪periodicAdjointOp F χ Z t, v t⟫ := by
  have hv_diff : Differentiable ℝ v := hv_c1.differentiable one_ne_zero
  have hZ_diff : Differentiable ℝ Z := hZ_c1.differentiable one_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ ⟪Z s, v s⟫) (⟪Z t, deriv v t⟫ + ⟪deriv Z t, v t⟫) t :=
    fun t _ ↦ (hZ_diff t).hasDerivAt.inner ℝ (hv_diff t).hasDerivAt
  have hint1 : IntervalIntegrable (fun t ↦ ⟪Z t, deriv v t⟫) volume 0 T :=
    (hZ_c1.continuous.inner (hv_c1.continuous_deriv le_rfl)).intervalIntegrable 0 T
  have hint2 : IntervalIntegrable (fun t ↦ ⟪deriv Z t, v t⟫) volume 0 T :=
    ((hZ_c1.continuous_deriv le_rfl).inner hv_c1.continuous).intervalIntegrable 0 T
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.add hint2)
  have hper0 : ⟪Z T, v T⟫ - ⟪Z 0, v 0⟫ = 0 := by
    have hv0 : v T = v 0 := by simpa using hv_per 0
    have hZ0 : Z T = Z 0 := by simpa using hZ_per 0
    rw [hv0, hZ0, sub_self]
  rw [hper0, intervalIntegral.integral_add hint1 hint2] at hftc
  have hibp : (∫ t in (0 : ℝ)..T, ⟪Z t, deriv v t⟫) =
      ∫ t in (0 : ℝ)..T, ⟪-deriv Z t, v t⟫ := by
    have hneg : (∫ t in (0 : ℝ)..T, ⟪-deriv Z t, v t⟫) =
        -∫ t in (0 : ℝ)..T, ⟪deriv Z t, v t⟫ := by
      simp_rw [inner_neg_left, intervalIntegral.integral_neg]
    rw [hneg]
    linarith
  have hadj : (∫ t in (0 : ℝ)..T, ⟪Z t, fderiv ℝ F (χ t) (v t)⟫) =
      ∫ t in (0 : ℝ)..T, ⟪(fderiv ℝ F (χ t)).adjoint (Z t), v t⟫ :=
    intervalIntegral.integral_congr fun t _ ↦
      (ContinuousLinearMap.adjoint_inner_left (fderiv ℝ F (χ t)) (v t) (Z t)).symm
  have hint3 : IntervalIntegrable (fun t ↦ ⟪Z t, fderiv ℝ F (χ t) (v t)⟫) volume 0 T :=
    (hZ_c1.continuous.inner (hDF.clm_apply hv_c1.continuous)).intervalIntegrable 0 T
  have hint4 : IntervalIntegrable (fun t ↦ ⟪-deriv Z t, v t⟫) volume 0 T :=
    ((hZ_c1.continuous_deriv le_rfl).neg.inner hv_c1.continuous).intervalIntegrable 0 T
  have hint5 : IntervalIntegrable
      (fun t ↦ ⟪(fderiv ℝ F (χ t)).adjoint (Z t), v t⟫) volume 0 T := by
    have hadj_cont : Continuous (fun t ↦ (fderiv ℝ F (χ t)).adjoint (Z t)) :=
      (ContinuousLinearMap.adjoint.continuous.comp hDF).clm_apply hZ_c1.continuous
    exact (hadj_cont.inner hv_c1.continuous).intervalIntegrable 0 T
  simp_rw [periodicVariationalOp_apply, periodicAdjointOp_apply, inner_sub_right, inner_sub_left]
  rw [intervalIntegral.integral_sub hint1 hint3, intervalIntegral.integral_sub hint4 hint5,
    hibp, hadj]

/-- Fredholm orthogonality necessity: if $\mathcal{L}^* Z = 0$ on $[0, T]$ and $\mathcal{L} v = p$
for a $C^1$ $T$-periodic $v$, then $\int_0^T \langle Z(t), p(t) \rangle\,dt = 0$. -/
theorem integral_inner_eq_zero_of_periodicVariationalOp_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → E} {χ v Z p : ℝ → E} {T : ℝ}
    (hv_c1 : ContDiff ℝ 1 v) (hv_per : Function.Periodic v T)
    (hZ_c1 : ContDiff ℝ 1 Z) (hZ_per : Function.Periodic Z T)
    (hDF : Continuous (fun t ↦ fderiv ℝ F (χ t)))
    (hZ_adj : ∀ t ∈ Set.uIcc (0 : ℝ) T, periodicAdjointOp F χ Z t = 0)
    (hv_eq : ∀ t ∈ Set.uIcc (0 : ℝ) T, periodicVariationalOp F χ v t = p t) :
    ∫ t in (0 : ℝ)..T, ⟪Z t, p t⟫ = 0 := by
  have h1 : (∫ t in (0 : ℝ)..T, ⟪Z t, p t⟫) =
      ∫ t in (0 : ℝ)..T, ⟪Z t, periodicVariationalOp F χ v t⟫ :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [hv_eq t ht]
  rw [h1, integral_inner_periodicVariationalOp_eq hv_c1 hv_per hZ_c1 hZ_per hDF]
  have h2 : (∫ t in (0 : ℝ)..T, ⟪periodicAdjointOp F χ Z t, v t⟫) =
      ∫ _ in (0 : ℝ)..T, (0 : ℝ) :=
    intervalIntegral.integral_congr fun t ht ↦ by rw [hZ_adj t ht, inner_zero_left]
  rw [h2, intervalIntegral.integral_zero]

/-- Malkin normalization: if $\phi(\chi(s)) = \omega s$ near $t$, $\chi'(t) = F(\chi(t))$, and
$\phi$ has gradient $g$ at $\chi(t)$, then $\langle g, F(\chi(t)) \rangle = \omega$. -/
theorem inner_grad_field_eq_of_phase_linear
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {F : E → E} {χ : ℝ → E} {ϕ : E → ℝ} {g : E} {t ω : ℝ}
    (hχ : HasDerivAt χ (F (χ t)) t) (hϕ : HasGradientAt ϕ g (χ t))
    (hlin : (fun s ↦ ϕ (χ s)) =ᶠ[𝓝 t] fun s ↦ ω * s) :
    ⟪g, F (χ t)⟫ = ω := by
  have h1 : HasDerivAt (fun s ↦ ϕ (χ s)) ⟪g, F (χ t)⟫ t := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hϕ.hasFDerivAt.comp_hasDerivAt t hχ
  have h2 : HasDerivAt (fun s ↦ ϕ (χ s)) ω t := by
    have hmul : HasDerivAt (fun s : ℝ ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    exact hmul.congr_of_eventuallyEq hlin
  exact h1.unique h2

/-- Equivalence between derivative-based and vector-field-based rescaled Malkin normalization
along $\gamma'(\rho) = \Omega^{-1} F(\gamma(\rho))$. -/
theorem rescaled_normalization_eq_deriv
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {γ q : ℝ → E} {Ω : ℝ}
    (hγ : ∀ ρ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt γ ((1 / Ω) • F (γ ρ)) ρ) :
    phaseAverage (fun ρ ↦ ⟪q ρ, deriv γ ρ⟫) =
      (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, F (γ ρ)⟫ := by
  rw [phaseAverage_def]
  have hint : (∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, deriv γ ρ⟫) =
      ∫ ρ in (0 : ℝ)..(2 * Real.pi), (1 / Ω) * ⟪q ρ, F (γ ρ)⟫ :=
    intervalIntegral.integral_congr fun ρ hρ ↦ by
      rw [(hγ ρ hρ).deriv, inner_smul_right]
  rw [hint, intervalIntegral.integral_const_mul]
  ring

/-- Rescaled-orbit Fredholm phase-drift extraction: if $q$ satisfies the rescaled normalization
$\frac{1}{2\pi\Omega}\int_0^{2\pi} \langle q(\rho), F(\gamma(\rho)) \rangle\,d\rho = 1$ and the
Fredholm orthogonality condition
$\frac{1}{2\pi}\int_0^{2\pi}
  \langle q(\rho), \frac{1}{\Omega}(K(\rho) - \dot{\varphi} F(\gamma(\rho))) \rangle\,d\rho = 0$,
then $\dot{\varphi} = \frac{1}{2\pi\Omega}\int_0^{2\pi} \langle q(\rho), K(\rho) \rangle\,d\rho$.
-/
theorem phaseDrift_eq_of_rescaled_orthogonality
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → E} {γ q K : ℝ → E} {Ω φDot : ℝ}
    (hΩ : Ω ≠ 0)
    (hnorm : (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, F (γ ρ)⟫ = 1)
    (horth : phaseAverage (fun ρ ↦ ⟪q ρ, (1 / Ω) • (K ρ - φDot • F (γ ρ))⟫) = 0)
    (hintK : IntervalIntegrable (fun ρ ↦ ⟪q ρ, K ρ⟫) volume 0 (2 * Real.pi))
    (hintF : IntervalIntegrable (fun ρ ↦ ⟪q ρ, F (γ ρ)⟫) volume 0 (2 * Real.pi)) :
    φDot = (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, K ρ⟫ := by
  have hfun : (fun ρ ↦ ⟪q ρ, (1 / Ω) • (K ρ - φDot • F (γ ρ))⟫) =
      fun ρ ↦ (1 / Ω) * (⟪q ρ, K ρ⟫ - φDot * ⟪q ρ, F (γ ρ)⟫) := by
    funext ρ
    rw [inner_smul_right, inner_sub_right, inner_smul_right]
  rw [hfun, phaseAverage_smul, phaseAverage_sub hintK (hintF.const_mul φDot),
    phaseAverage_smul] at horth
  have hdiff : phaseAverage (fun ρ ↦ ⟪q ρ, K ρ⟫) -
      φDot * phaseAverage (fun ρ ↦ ⟪q ρ, F (γ ρ)⟫) = 0 :=
    (mul_eq_zero.mp horth).resolve_left (one_div_ne_zero hΩ)
  have heq : phaseAverage (fun ρ ↦ ⟪q ρ, K ρ⟫) =
      φDot * phaseAverage (fun ρ ↦ ⟪q ρ, F (γ ρ)⟫) :=
    sub_eq_zero.mp hdiff
  rw [phaseAverage_def, phaseAverage_def] at heq
  have hscaled := congrArg (fun x : ℝ ↦ Ω⁻¹ * x) heq
  have hlhs : Ω⁻¹ * ((2 * Real.pi)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, K ρ⟫) =
      (2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, K ρ⟫ := by
    ring
  have hrhs : Ω⁻¹ * (φDot * ((2 * Real.pi)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, F (γ ρ)⟫)) =
      φDot * ((2 * Real.pi * Ω)⁻¹ * ∫ ρ in (0 : ℝ)..(2 * Real.pi), ⟪q ρ, F (γ ρ)⟫) := by
    ring
  rw [hlhs, hrhs, hnorm, mul_one] at hscaled
  exact hscaled.symm

end MalkinFredholm

end Dynamics
