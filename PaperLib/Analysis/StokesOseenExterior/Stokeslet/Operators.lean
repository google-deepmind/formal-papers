module

public import PaperLib.Analysis.StokesOseenExterior.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Harmonic.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Classical Stokes and Oseen Operators and Energy Dissipation

This module develops classical stationary Stokes and Oseen differential operators and solution
predicates on finite-dimensional real inner product spaces, together with their algebraic
calculus (zero-drift reduction, superposition, pressure gauge invariance, harmonic potential
flows, and non-vacuity witnesses), compact-support $L^2(\mu)$ orthogonality of constant-drift
convection and pressure gradients, the exact Oseen and Stokes energy dissipation identities,
and whole-space uniqueness of compactly supported classical solutions.

## Main declarations

* `TauCeti.PDE.stokesResidual`, `TauCeti.PDE.oseenResidual`: pointwise Stokes and Oseen momentum
  residuals $-\nu \Delta u(x) + \nabla p(x)$ and $-\nu \Delta u(x) + D u(x)(U) + \nabla p(x)$.
* `TauCeti.PDE.IsClassicalStokesSolutionOn`, `TauCeti.PDE.IsClassicalOseenSolutionOn`: classical
  solutions $(u, p)$ of the forced stationary Stokes and Oseen systems on $\Omega \subseteq E$.
* `TauCeti.PDE.IsHomogeneousStokesOn`, `TauCeti.PDE.IsHomogeneousOseenOn`: homogeneous ($f = 0$)
  classical Stokes and Oseen solutions on $\Omega \subseteq E$.
* `TauCeti.PDE.isHomogeneousOseenOn_gradient_of_harmonicOnNhd`,
  `TauCeti.PDE.isHomogeneousStokesOn_gradient_of_harmonicOnNhd`: potential flows
  $(u, p) = (\nabla \varphi, -\langle U, \nabla \varphi \rangle)$ of harmonic scalar potentials
  solve the homogeneous Oseen (and, for $U = 0$, Stokes) system.
* `TauCeti.PDE.integral_inner_fderiv_const_self_eq_zero`,
  `TauCeti.PDE.integral_inner_gradient_eq_zero_of_pointwiseDiv_eq_zero`,
  `TauCeti.PDE.integral_inner_oseenResidual_self_eq`,
  `TauCeti.PDE.integral_inner_stokesResidual_self_eq`,
  `TauCeti.PDE.eq_zero_of_oseenResidual_eq_zero`,
  `TauCeti.PDE.eq_zero_of_stokesResidual_eq_zero`: compact-support $L^2(\mu)$ orthogonality, exact
  Oseen and Stokes energy dissipation identities, and whole-space uniqueness of compactly
  supported classical solutions.

## Source correspondence

* — module overview and conventions.
* — `TauCeti.PDE.stokesResidual`,
  `TauCeti.PDE.oseenResidual`, `TauCeti.PDE.IsClassicalStokesSolutionOn`,
  `TauCeti.PDE.IsClassicalOseenSolutionOn`, `TauCeti.PDE.IsHomogeneousStokesOn`,
  `TauCeti.PDE.IsHomogeneousOseenOn`.
* — `TauCeti.PDE.oseenResidual_zero_drift`,
  `TauCeti.PDE.isClassicalOseenSolutionOn_zero_drift_iff`,
  `TauCeti.PDE.isHomogeneousOseenOn_zero_drift_iff`, `TauCeti.PDE.IsClassicalOseenSolutionOn.add`,
  `TauCeti.PDE.IsClassicalOseenSolutionOn.smul`, `TauCeti.PDE.IsClassicalStokesSolutionOn.add`,
  `TauCeti.PDE.IsClassicalStokesSolutionOn.smul`, `TauCeti.PDE.stokesResidual_add_const_pressure`,
  `TauCeti.PDE.oseenResidual_add_const_pressure`,
  `TauCeti.PDE.IsClassicalOseenSolutionOn.add_const_pressure`,
  `TauCeti.PDE.IsClassicalStokesSolutionOn.add_const_pressure`,
  `TauCeti.PDE.isClassicalOseenSolutionOn_const_force`,
  `TauCeti.PDE.isClassicalStokesSolutionOn_const_force`,
  `TauCeti.PDE.isHomogeneousOseenOn_const`, `TauCeti.PDE.isHomogeneousStokesOn_const`,
  `TauCeti.PDE.isHomogeneousOseenOn_gradient_of_harmonicOnNhd`,
  `TauCeti.PDE.isHomogeneousStokesOn_gradient_of_harmonicOnNhd`,
  `TauCeti.PDE.not_isClassicalOseenSolutionOn_id`,
  `TauCeti.PDE.not_isClassicalStokesSolutionOn_id`,
  `TauCeti.PDE.not_isHomogeneousOseenOn_id`, `TauCeti.PDE.not_isHomogeneousStokesOn_id`,
  `TauCeti.PDE.isHomogeneousStokesOn_planarShearVelocity_id`.
* —
  `TauCeti.PDE.integral_inner_fderiv_const_self_eq_zero`,
  `TauCeti.PDE.integral_inner_gradient_eq_zero_of_pointwiseDiv_eq_zero`,
  `TauCeti.PDE.integral_inner_oseenResidual_self_eq`,
  `TauCeti.PDE.integral_inner_stokesResidual_self_eq`,
  `TauCeti.PDE.eq_zero_of_oseenResidual_eq_zero`, `TauCeti.PDE.eq_zero_of_stokesResidual_eq_zero`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open InnerProductSpace Laplacian _root_.MeasureTheory Topology
open scoped ContDiff Gradient RealInnerProductSpace

/-! ### Classical Stokes and Oseen momentum residuals and solution predicates -/

section Operators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Pointwise Stokes momentum residual
$\mathcal{S}_\nu(u, p)(x) = -\nu \Delta u(x) + \nabla p(x)$. -/
def stokesResidual (ν : ℝ) (u : E → E) (p : E → ℝ) (x : E) : E := -(ν • Δ u x) + ∇ p x

/-- Definitional unfolding of the pointwise Stokes momentum residual `stokesResidual`. -/
theorem stokesResidual_def (ν : ℝ) (u : E → E) (p : E → ℝ) (x : E) :
    stokesResidual ν u p x = -(ν • Δ u x) + ∇ p x := by rw [stokesResidual]

/-- Pointwise Stokes momentum residual of constant velocity and pressure fields vanishes. -/
theorem stokesResidual_const (ν : ℝ) (v₀ : E) (c₀ : ℝ) (x : E) :
    stokesResidual ν (fun _ : E ↦ v₀) (fun _ : E ↦ c₀) x = 0 := by
  rw [stokesResidual_def, laplacian_const]; simp [gradient]

/-- Pointwise Stokes momentum residual of zero velocity and pressure fields vanishes. -/
theorem stokesResidual_zero (ν : ℝ) (x : E) : stokesResidual ν (0 : E → E) (0 : E → ℝ) x = 0 :=
  stokesResidual_const ν 0 0 x

/-- Pointwise Oseen momentum residual $\mathcal{O}_{\nu, U}(u, p)(x) =
-\nu \Delta u(x) + D u(x)(U) + \nabla p(x)$ with viscosity $\nu$ and constant drift $U \in E$. -/
def oseenResidual (ν : ℝ) (U : E) (u : E → E) (p : E → ℝ) (x : E) : E :=
  -(ν • Δ u x) + fderiv ℝ u x U + ∇ p x

/-- Definitional unfolding of the pointwise Oseen momentum residual `oseenResidual`. -/
theorem oseenResidual_def (ν : ℝ) (U : E) (u : E → E) (p : E → ℝ) (x : E) :
    oseenResidual ν U u p x = -(ν • Δ u x) + fderiv ℝ u x U + ∇ p x := by rw [oseenResidual]

/-- At zero drift $U = 0$, the Oseen momentum residual coincides with the Stokes residual. -/
@[simp, grind =]
theorem oseenResidual_zero_drift (ν : ℝ) (u : E → E) (p : E → ℝ) (x : E) :
    oseenResidual ν 0 u p x = stokesResidual ν u p x := by
  rw [oseenResidual_def, stokesResidual_def]; simp

/-- Pointwise Oseen momentum residual of constant velocity and pressure fields vanishes. -/
theorem oseenResidual_const (ν : ℝ) (U v₀ : E) (c₀ : ℝ) (x : E) :
    oseenResidual ν U (fun _ : E ↦ v₀) (fun _ : E ↦ c₀) x = 0 := by
  rw [oseenResidual_def, laplacian_const]; simp [gradient]

/-- Pointwise Oseen momentum residual of zero velocity and pressure fields vanishes. -/
theorem oseenResidual_zero (ν : ℝ) (U : E) (x : E) :
    oseenResidual ν U (0 : E → E) (0 : E → ℝ) x = 0 :=
  oseenResidual_const ν U 0 0 x

/-- Classical Stokes solution $(u, p)$ on $\Omega \subseteq E$ with viscosity $\nu$ and forcing $f$:
$u \in C^2(\Omega)$, $p$ is differentiable on $\Omega$, $\mathrm{div}\,u = 0$, and
$\mathcal{S}_\nu(u, p) = f$ on $\Omega$. -/
def IsClassicalStokesSolutionOn (Ω : Set E) (ν : ℝ) (f u : E → E) (p : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ DifferentiableOn ℝ p Ω ∧
    (∀ x ∈ Ω, pointwiseDiv u x = 0) ∧ (∀ x ∈ Ω, stokesResidual ν u p x = f x)

/-- Definitional equality for the classical Stokes solution predicate
`IsClassicalStokesSolutionOn`. -/
theorem isClassicalStokesSolutionOn_def (Ω : Set E) (ν : ℝ) (f u : E → E) (p : E → ℝ) :
    IsClassicalStokesSolutionOn Ω ν f u p = (ContDiffOn ℝ 2 u Ω ∧ DifferentiableOn ℝ p Ω ∧
      (∀ x ∈ Ω, pointwiseDiv u x = 0) ∧ (∀ x ∈ Ω, stokesResidual ν u p x = f x)) := by
  rw [IsClassicalStokesSolutionOn]

/-- Equivalence characterization of `IsClassicalStokesSolutionOn`. -/
@[simp, grind =] theorem isClassicalStokesSolutionOn_iff {Ω : Set E} {ν : ℝ} {f u : E → E}
    {p : E → ℝ} : IsClassicalStokesSolutionOn Ω ν f u p ↔ ContDiffOn ℝ 2 u Ω ∧
      DifferentiableOn ℝ p Ω ∧ (∀ x ∈ Ω, pointwiseDiv u x = 0) ∧
      (∀ x ∈ Ω, stokesResidual ν u p x = f x) := by rw [IsClassicalStokesSolutionOn]

/-- The velocity field of a classical Stokes solution is $C^2$ on $\Omega$. -/
theorem IsClassicalStokesSolutionOn.contDiffOn_vel {Ω : Set E} {ν : ℝ} {f u : E → E} {p : E → ℝ}
    (h : IsClassicalStokesSolutionOn Ω ν f u p) : ContDiffOn ℝ 2 u Ω := h.1

/-- The pressure field of a classical Stokes solution is differentiable on $\Omega$. -/
theorem IsClassicalStokesSolutionOn.differentiableOn_press {Ω : Set E} {ν : ℝ} {f u : E → E}
    {p : E → ℝ} (h : IsClassicalStokesSolutionOn Ω ν f u p) : DifferentiableOn ℝ p Ω := h.2.1

/-- The velocity field of a classical Stokes solution has vanishing divergence on $\Omega$. -/
theorem IsClassicalStokesSolutionOn.pointwiseDiv_eq_zero {Ω : Set E} {ν : ℝ} {f u : E → E}
    {p : E → ℝ} (h : IsClassicalStokesSolutionOn Ω ν f u p) {x : E} (hx : x ∈ Ω) :
    pointwiseDiv u x = 0 := h.2.2.1 x hx

/-- A classical Stokes solution satisfies the pointwise momentum balance
$\mathcal{S}_\nu(u, p)(x) = f(x)$ at every $x \in \Omega$. -/
theorem IsClassicalStokesSolutionOn.stokesResidual_eq {Ω : Set E} {ν : ℝ} {f u : E → E}
    {p : E → ℝ} (h : IsClassicalStokesSolutionOn Ω ν f u p) {x : E} (hx : x ∈ Ω) :
    stokesResidual ν u p x = f x := h.2.2.2 x hx

/-- The velocity field of a classical Stokes solution is classically divergence-free on $\Omega$. -/
theorem IsClassicalStokesSolutionOn.isClassicalDivergenceFreeOn {Ω : Set E} {ν : ℝ} {f u : E → E}
    {p : E → ℝ} (h : IsClassicalStokesSolutionOn Ω ν f u p) : IsClassicalDivergenceFreeOn Ω u :=
  ⟨h.contDiffOn_vel.differentiableOn (by norm_num), h.2.2.1⟩

/-- Restriction of a classical Stokes solution to a subset $\Omega_1 \subseteq \Omega_2$. -/
theorem IsClassicalStokesSolutionOn.mono {Ω₁ Ω₂ : Set E} {ν : ℝ} {f u : E → E} {p : E → ℝ}
    (h : IsClassicalStokesSolutionOn Ω₂ ν f u p) (hsub : Ω₁ ⊆ Ω₂) :
    IsClassicalStokesSolutionOn Ω₁ ν f u p :=
  ⟨h.1.mono hsub, h.2.1.mono hsub, fun x hx ↦ h.2.2.1 x (hsub hx), fun x hx ↦ h.2.2.2 x (hsub hx)⟩

/-- Classical Oseen solution $(u, p)$ on $\Omega \subseteq E$ with viscosity $\nu$, drift $U$, and
forcing $f$: $u \in C^2(\Omega)$, $p$ is differentiable on $\Omega$, $\mathrm{div}\,u = 0$, and
$\mathcal{O}_{\nu, U}(u, p) = f$ on $\Omega$. -/
def IsClassicalOseenSolutionOn (Ω : Set E) (ν : ℝ) (U : E) (f u : E → E) (p : E → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ DifferentiableOn ℝ p Ω ∧
    (∀ x ∈ Ω, pointwiseDiv u x = 0) ∧ (∀ x ∈ Ω, oseenResidual ν U u p x = f x)

/-- Definitional equality for the classical Oseen solution predicate
`IsClassicalOseenSolutionOn`. -/
theorem isClassicalOseenSolutionOn_def (Ω : Set E) (ν : ℝ) (U : E) (f u : E → E) (p : E → ℝ) :
    IsClassicalOseenSolutionOn Ω ν U f u p = (ContDiffOn ℝ 2 u Ω ∧ DifferentiableOn ℝ p Ω ∧
      (∀ x ∈ Ω, pointwiseDiv u x = 0) ∧ (∀ x ∈ Ω, oseenResidual ν U u p x = f x)) := by
  rw [IsClassicalOseenSolutionOn]

/-- Equivalence characterization of `IsClassicalOseenSolutionOn`. -/
@[simp, grind =] theorem isClassicalOseenSolutionOn_iff {Ω : Set E} {ν : ℝ} {U : E} {f u : E → E}
    {p : E → ℝ} : IsClassicalOseenSolutionOn Ω ν U f u p ↔ ContDiffOn ℝ 2 u Ω ∧
      DifferentiableOn ℝ p Ω ∧ (∀ x ∈ Ω, pointwiseDiv u x = 0) ∧
      (∀ x ∈ Ω, oseenResidual ν U u p x = f x) := by rw [IsClassicalOseenSolutionOn]

/-- The velocity field of a classical Oseen solution is $C^2$ on $\Omega$. -/
theorem IsClassicalOseenSolutionOn.contDiffOn_vel {Ω : Set E} {ν : ℝ} {U : E} {f u : E → E}
    {p : E → ℝ} (h : IsClassicalOseenSolutionOn Ω ν U f u p) : ContDiffOn ℝ 2 u Ω := h.1

/-- The pressure field of a classical Oseen solution is differentiable on $\Omega$. -/
theorem IsClassicalOseenSolutionOn.differentiableOn_press {Ω : Set E} {ν : ℝ} {U : E} {f u : E → E}
    {p : E → ℝ} (h : IsClassicalOseenSolutionOn Ω ν U f u p) : DifferentiableOn ℝ p Ω := h.2.1

/-- The velocity field of a classical Oseen solution has vanishing divergence on $\Omega$. -/
theorem IsClassicalOseenSolutionOn.pointwiseDiv_eq_zero {Ω : Set E} {ν : ℝ} {U : E} {f u : E → E}
    {p : E → ℝ} (h : IsClassicalOseenSolutionOn Ω ν U f u p) {x : E} (hx : x ∈ Ω) :
    pointwiseDiv u x = 0 := h.2.2.1 x hx

/-- A classical Oseen solution satisfies the pointwise momentum balance
$\mathcal{O}_{\nu, U}(u, p)(x) = f(x)$ at every $x \in \Omega$. -/
theorem IsClassicalOseenSolutionOn.oseenResidual_eq {Ω : Set E} {ν : ℝ} {U : E} {f u : E → E}
    {p : E → ℝ} (h : IsClassicalOseenSolutionOn Ω ν U f u p) {x : E} (hx : x ∈ Ω) :
    oseenResidual ν U u p x = f x := h.2.2.2 x hx

/-- The velocity field of a classical Oseen solution is classically divergence-free on $\Omega$. -/
theorem IsClassicalOseenSolutionOn.isClassicalDivergenceFreeOn {Ω : Set E} {ν : ℝ} {U : E}
    {f u : E → E} {p : E → ℝ} (h : IsClassicalOseenSolutionOn Ω ν U f u p) :
    IsClassicalDivergenceFreeOn Ω u :=
  ⟨h.contDiffOn_vel.differentiableOn (by norm_num), h.2.2.1⟩

/-- Restriction of a classical Oseen solution to a subset $\Omega_1 \subseteq \Omega_2$. -/
theorem IsClassicalOseenSolutionOn.mono {Ω₁ Ω₂ : Set E} {ν : ℝ} {U : E} {f u : E → E} {p : E → ℝ}
    (h : IsClassicalOseenSolutionOn Ω₂ ν U f u p) (hsub : Ω₁ ⊆ Ω₂) :
    IsClassicalOseenSolutionOn Ω₁ ν U f u p :=
  ⟨h.1.mono hsub, h.2.1.mono hsub, fun x hx ↦ h.2.2.1 x (hsub hx), fun x hx ↦ h.2.2.2 x (hsub hx)⟩

/-- Homogeneous classical Stokes solution ($f = 0$) on $\Omega \subseteq E$. -/
def IsHomogeneousStokesOn (Ω : Set E) (ν : ℝ) (u : E → E) (p : E → ℝ) : Prop :=
  IsClassicalStokesSolutionOn Ω ν 0 u p

/-- Definitional equality for the homogeneous classical Stokes solution predicate
`IsHomogeneousStokesOn`. -/
theorem isHomogeneousStokesOn_def (Ω : Set E) (ν : ℝ) (u : E → E) (p : E → ℝ) :
    IsHomogeneousStokesOn Ω ν u p = IsClassicalStokesSolutionOn Ω ν 0 u p := by
  rw [IsHomogeneousStokesOn]

/-- Equivalence characterization of `IsHomogeneousStokesOn`. -/
@[simp, grind =] theorem isHomogeneousStokesOn_iff {Ω : Set E} {ν : ℝ} {u : E → E} {p : E → ℝ} :
    IsHomogeneousStokesOn Ω ν u p ↔ IsClassicalStokesSolutionOn Ω ν 0 u p := by
  rw [IsHomogeneousStokesOn]

/-- Restriction of a homogeneous classical Stokes solution to a subset $\Omega_1 \subseteq
\Omega_2$. -/
theorem IsHomogeneousStokesOn.mono {Ω₁ Ω₂ : Set E} {ν : ℝ} {u : E → E} {p : E → ℝ}
    (h : IsHomogeneousStokesOn Ω₂ ν u p) (hsub : Ω₁ ⊆ Ω₂) : IsHomogeneousStokesOn Ω₁ ν u p := by
  rw [isHomogeneousStokesOn_iff] at h ⊢; exact h.mono hsub

/-- Homogeneous classical Oseen solution ($f = 0$) on $\Omega \subseteq E$. -/
def IsHomogeneousOseenOn (Ω : Set E) (ν : ℝ) (U : E) (u : E → E) (p : E → ℝ) : Prop :=
  IsClassicalOseenSolutionOn Ω ν U 0 u p

/-- Definitional equality for the homogeneous classical Oseen solution predicate
`IsHomogeneousOseenOn`. -/
theorem isHomogeneousOseenOn_def (Ω : Set E) (ν : ℝ) (U : E) (u : E → E) (p : E → ℝ) :
    IsHomogeneousOseenOn Ω ν U u p = IsClassicalOseenSolutionOn Ω ν U 0 u p := by
  rw [IsHomogeneousOseenOn]

/-- Equivalence characterization of `IsHomogeneousOseenOn`. -/
@[simp, grind =] theorem isHomogeneousOseenOn_iff {Ω : Set E} {ν : ℝ} {U : E} {u : E → E}
    {p : E → ℝ} : IsHomogeneousOseenOn Ω ν U u p ↔ IsClassicalOseenSolutionOn Ω ν U 0 u p := by
  rw [IsHomogeneousOseenOn]

/-- Restriction of a homogeneous classical Oseen solution to a subset $\Omega_1 \subseteq
\Omega_2$. -/
theorem IsHomogeneousOseenOn.mono {Ω₁ Ω₂ : Set E} {ν : ℝ} {U : E} {u : E → E} {p : E → ℝ}
    (h : IsHomogeneousOseenOn Ω₂ ν U u p) (hsub : Ω₁ ⊆ Ω₂) : IsHomogeneousOseenOn Ω₁ ν U u p := by
  rw [isHomogeneousOseenOn_iff] at h ⊢; exact h.mono hsub

/-! ### Zero-drift reduction, superposition, pressure gauge invariance, and witnesses -/

/-- Zero-drift Oseen solutions on $\Omega$ coincide with classical Stokes solutions on $\Omega$. -/
@[simp high, grind =]
theorem isClassicalOseenSolutionOn_zero_drift_iff {Ω : Set E} {ν : ℝ} {f u : E → E} {p : E → ℝ} :
    IsClassicalOseenSolutionOn Ω ν 0 f u p ↔ IsClassicalStokesSolutionOn Ω ν f u p := by simp

/-- Homogeneous zero-drift Oseen solutions coincide with homogeneous Stokes solutions. -/
@[simp high, grind =]
theorem isHomogeneousOseenOn_zero_drift_iff {Ω : Set E} {ν : ℝ} {u : E → E} {p : E → ℝ} :
    IsHomogeneousOseenOn Ω ν 0 u p ↔ IsHomogeneousStokesOn Ω ν u p := by simp

/-- Superposition of classical Oseen solutions on an open set $\Omega \subseteq E$. -/
theorem IsClassicalOseenSolutionOn.add {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ} {U : E}
    {f₁ f₂ u₁ u₂ : E → E} {p₁ p₂ : E → ℝ} (h₁ : IsClassicalOseenSolutionOn Ω ν U f₁ u₁ p₁)
    (h₂ : IsClassicalOseenSolutionOn Ω ν U f₂ u₂ p₂) :
    IsClassicalOseenSolutionOn Ω ν U (f₁ + f₂) (u₁ + u₂) (p₁ + p₂) := by
  refine ⟨h₁.1.add h₂.1, h₁.2.1.add h₂.2.1, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hu₁ := (h₁.1.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
    have hu₂ := (h₂.1.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
    rw [pointwiseDiv_apply, fderiv_add hu₁ hu₂, ContinuousLinearMap.toLinearMap_add, map_add,
      ← pointwiseDiv_apply, ← pointwiseDiv_apply, h₁.pointwiseDiv_eq_zero hx,
      h₂.pointwiseDiv_eq_zero hx, add_zero]
  · have hu₁c := h₁.1.contDiffAt (hΩ.mem_nhds hx)
    have hu₂c := h₂.1.contDiffAt (hΩ.mem_nhds hx)
    rw [oseenResidual_def, hu₁c.laplacian_add hu₂c,
      fderiv_add (hu₁c.differentiableAt (by norm_num)) (hu₂c.differentiableAt (by norm_num)),
      TauCeti.gradient_add (h₁.2.1.differentiableAt (hΩ.mem_nhds hx))
        (h₂.2.1.differentiableAt (hΩ.mem_nhds hx)),
      add_apply, smul_add, neg_add, Pi.add_apply, ← h₁.oseenResidual_eq hx,
      ← h₂.oseenResidual_eq hx, oseenResidual_def, oseenResidual_def]
    abel

/-- Scalar multiplication of a classical Oseen solution on an open set $\Omega \subseteq E$. -/
theorem IsClassicalOseenSolutionOn.smul {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ} {U : E}
    {f u : E → E} {p : E → ℝ} (c : ℝ) (h : IsClassicalOseenSolutionOn Ω ν U f u p) :
    IsClassicalOseenSolutionOn Ω ν U (c • f) (c • u) (c • p) := by
  refine ⟨h.1.const_smul c, h.2.1.const_smul c, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hud := (h.1.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hx)
    rw [pointwiseDiv_apply, fderiv_const_smul hud, ContinuousLinearMap.toLinearMap_smul, map_smul,
      ← pointwiseDiv_apply, h.pointwiseDiv_eq_zero hx, smul_zero]
  · have huc := h.1.contDiffAt (hΩ.mem_nhds hx)
    have hgp : ∇ (c • p) x = c • ∇ p x := by
      simpa using TauCeti.gradient_const_smul (f := p) (x := x) c
    rw [oseenResidual_def, laplacian_smul c huc,
      fderiv_const_smul (huc.differentiableAt (by norm_num)), hgp, smul_apply, smul_comm ν c,
      Pi.smul_apply, ← h.oseenResidual_eq hx, oseenResidual_def, smul_add, smul_add, smul_neg]

/-- Negation of a classical Oseen solution on an open set $\Omega \subseteq E$. -/
theorem IsClassicalOseenSolutionOn.neg {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ} {U : E}
    {f u : E → E} {p : E → ℝ} (h : IsClassicalOseenSolutionOn Ω ν U f u p) :
    IsClassicalOseenSolutionOn Ω ν U (-f) (-u) (-p) := by simpa using h.smul hΩ (-1 : ℝ)

/-- Difference of classical Oseen solutions on an open set $\Omega \subseteq E$. -/
theorem IsClassicalOseenSolutionOn.sub {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ} {U : E}
    {f₁ f₂ u₁ u₂ : E → E} {p₁ p₂ : E → ℝ} (h₁ : IsClassicalOseenSolutionOn Ω ν U f₁ u₁ p₁)
    (h₂ : IsClassicalOseenSolutionOn Ω ν U f₂ u₂ p₂) :
    IsClassicalOseenSolutionOn Ω ν U (f₁ - f₂) (u₁ - u₂) (p₁ - p₂) := by
  simpa [sub_eq_add_neg] using h₁.add hΩ (h₂.neg hΩ)

/-- Superposition of classical Stokes solutions on an open set $\Omega \subseteq E$. -/
theorem IsClassicalStokesSolutionOn.add {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ}
    {f₁ f₂ u₁ u₂ : E → E} {p₁ p₂ : E → ℝ} (h₁ : IsClassicalStokesSolutionOn Ω ν f₁ u₁ p₁)
    (h₂ : IsClassicalStokesSolutionOn Ω ν f₂ u₂ p₂) :
    IsClassicalStokesSolutionOn Ω ν (f₁ + f₂) (u₁ + u₂) (p₁ + p₂) := by
  rw [← isClassicalOseenSolutionOn_zero_drift_iff] at h₁ h₂ ⊢; exact h₁.add hΩ h₂

/-- Scalar multiplication of a classical Stokes solution on an open set $\Omega \subseteq E$. -/
theorem IsClassicalStokesSolutionOn.smul {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ}
    {f u : E → E} {p : E → ℝ} (c : ℝ) (h : IsClassicalStokesSolutionOn Ω ν f u p) :
    IsClassicalStokesSolutionOn Ω ν (c • f) (c • u) (c • p) := by
  rw [← isClassicalOseenSolutionOn_zero_drift_iff] at h ⊢; exact h.smul hΩ c

/-- Negation of a classical Stokes solution on an open set $\Omega \subseteq E$. -/
theorem IsClassicalStokesSolutionOn.neg {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ}
    {f u : E → E} {p : E → ℝ} (h : IsClassicalStokesSolutionOn Ω ν f u p) :
    IsClassicalStokesSolutionOn Ω ν (-f) (-u) (-p) := by simpa using h.smul hΩ (-1 : ℝ)

/-- Difference of classical Stokes solutions on an open set $\Omega \subseteq E$. -/
theorem IsClassicalStokesSolutionOn.sub {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ}
    {f₁ f₂ u₁ u₂ : E → E} {p₁ p₂ : E → ℝ} (h₁ : IsClassicalStokesSolutionOn Ω ν f₁ u₁ p₁)
    (h₂ : IsClassicalStokesSolutionOn Ω ν f₂ u₂ p₂) :
    IsClassicalStokesSolutionOn Ω ν (f₁ - f₂) (u₁ - u₂) (p₁ - p₂) := by
  simpa [sub_eq_add_neg] using h₁.add hΩ (h₂.neg hΩ)

/-- Pressure gauge invariance of the pointwise Stokes residual at a differentiable point of $p$. -/
theorem stokesResidual_add_const_pressure (ν : ℝ) (u : E → E) {p : E → ℝ} (c₀ : ℝ) {x : E}
    (hp : DifferentiableAt ℝ p x) :
    stokesResidual ν u (fun y ↦ p y + c₀) x = stokesResidual ν u p x := by
  rw [stokesResidual_def, stokesResidual_def, show (fun y ↦ p y + c₀) = p + fun _ ↦ c₀ from rfl,
    TauCeti.gradient_add hp (differentiableAt_const c₀)]
  simp [gradient]

/-- Pressure gauge invariance of the pointwise Oseen residual at a differentiable point of $p$. -/
theorem oseenResidual_add_const_pressure (ν : ℝ) (U : E) (u : E → E) {p : E → ℝ} (c₀ : ℝ) {x : E}
    (hp : DifferentiableAt ℝ p x) :
    oseenResidual ν U u (fun y ↦ p y + c₀) x = oseenResidual ν U u p x := by
  rw [oseenResidual_def, oseenResidual_def, show (fun y ↦ p y + c₀) = p + fun _ ↦ c₀ from rfl,
    TauCeti.gradient_add hp (differentiableAt_const c₀)]
  simp [gradient]

/-- Pressure gauge invariance for classical Oseen solutions on an open set $\Omega \subseteq E$. -/
theorem IsClassicalOseenSolutionOn.add_const_pressure {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ} {U : E}
    {f u : E → E} {p : E → ℝ} (h : IsClassicalOseenSolutionOn Ω ν U f u p) (c₀ : ℝ) :
    IsClassicalOseenSolutionOn Ω ν U f u (fun x ↦ p x + c₀) :=
  ⟨h.1, h.2.1.add_const c₀, h.2.2.1, fun x hx ↦ by
    rw [oseenResidual_add_const_pressure ν U u c₀ (h.2.1.differentiableAt (hΩ.mem_nhds hx)),
      h.oseenResidual_eq hx]⟩

/-- Pressure gauge invariance for classical Stokes solutions on an open set $\Omega \subseteq E$. -/
theorem IsClassicalStokesSolutionOn.add_const_pressure {Ω : Set E} (hΩ : IsOpen Ω) {ν : ℝ}
    {f u : E → E} {p : E → ℝ} (h : IsClassicalStokesSolutionOn Ω ν f u p) (c₀ : ℝ) :
    IsClassicalStokesSolutionOn Ω ν f u (fun x ↦ p x + c₀) := by
  rw [← isClassicalOseenSolutionOn_zero_drift_iff] at h ⊢; exact h.add_const_pressure hΩ c₀

/-- Constant velocity $v_0$ and linear hydrostatic pressure $p(x) = \langle f_0, x \rangle$ solve
the classical Oseen system with constant forcing $f_0$ on every subset $\Omega \subseteq E$. -/
theorem isClassicalOseenSolutionOn_const_force (Ω : Set E) (ν : ℝ) (U f₀ v₀ : E) :
    IsClassicalOseenSolutionOn Ω ν U (fun _ ↦ f₀) (fun _ ↦ v₀) (fun x ↦ ⟪f₀, x⟫_ℝ) := by
  refine ⟨contDiffOn_const, (innerSL ℝ f₀).differentiable.differentiableOn,
    fun x _ ↦ pointwiseDiv_const v₀ x, fun x _ ↦ ?_⟩
  have hgrad : HasGradientAt (fun y : E ↦ ⟪f₀, y⟫_ℝ) f₀ x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (innerSL ℝ f₀).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
  rw [oseenResidual_def, laplacian_const, hgrad.gradient]
  simp

/-- Constant velocity $v_0$ and linear hydrostatic pressure $p(x) = \langle f_0, x \rangle$ solve
the classical Stokes system with constant forcing $f_0$ on every subset $\Omega \subseteq E$. -/
theorem isClassicalStokesSolutionOn_const_force (Ω : Set E) (ν : ℝ) (f₀ v₀ : E) :
    IsClassicalStokesSolutionOn Ω ν (fun _ ↦ f₀) (fun _ ↦ v₀) (fun x ↦ ⟪f₀, x⟫_ℝ) := by
  rw [← isClassicalOseenSolutionOn_zero_drift_iff]
  exact isClassicalOseenSolutionOn_const_force Ω ν 0 f₀ v₀

/-- Constant velocity $v_0$ and constant pressure $c_0$ solve the homogeneous Oseen system on every
subset $\Omega \subseteq E$. -/
theorem isHomogeneousOseenOn_const (Ω : Set E) (ν : ℝ) (U v₀ : E) (c₀ : ℝ) :
    IsHomogeneousOseenOn Ω ν U (fun _ ↦ v₀) (fun _ ↦ c₀) :=
  ⟨contDiffOn_const, differentiableOn_const c₀, fun x _ ↦ pointwiseDiv_const v₀ x,
    fun x _ ↦ oseenResidual_const ν U v₀ c₀ x⟩

/-- Constant velocity $v_0$ and constant pressure $c_0$ solve the homogeneous Stokes system on every
subset $\Omega \subseteq E$. -/
theorem isHomogeneousStokesOn_const (Ω : Set E) (ν : ℝ) (v₀ : E) (c₀ : ℝ) :
    IsHomogeneousStokesOn Ω ν (fun _ ↦ v₀) (fun _ ↦ c₀) := by
  rw [← isHomogeneousOseenOn_zero_drift_iff]; exact isHomogeneousOseenOn_const Ω ν 0 v₀ c₀

/-- **Harmonic potential flows solve the homogeneous Oseen system.** If $\varphi : E \to \mathbb{R}$
is harmonic on a neighborhood of every point of $\Omega \subseteq E$, then the irrotational velocity
$u = \nabla \varphi$ together with the linearized Bernoulli pressure
$p(y) = -\langle U, \nabla \varphi(y) \rangle$ solves the homogeneous classical Oseen system with
viscosity $\nu$ and constant drift $U$ on $\Omega$. -/
theorem isHomogeneousOseenOn_gradient_of_harmonicOnNhd {Ω : Set E} (ν : ℝ) (U : E) {φ : E → ℝ}
    (hhar : HarmonicOnNhd φ Ω) :
    IsHomogeneousOseenOn Ω ν U (∇ φ) (fun y ↦ -⟪U, ∇ φ y⟫_ℝ) := by
  have hg2 : ContDiffOn ℝ 2 (∇ φ) Ω := hhar.gradient.contDiffOn
  have hp_diff : DifferentiableOn ℝ (fun y ↦ -⟪U, ∇ φ y⟫_ℝ) Ω :=
    ((differentiableOn_const U).inner ℝ (hg2.differentiableOn (by norm_num))).neg
  refine ⟨hg2, hp_diff, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [pointwiseDiv_gradient, (hhar x hx).2.self_of_nhds, Pi.zero_apply]
  · have hφ2 : ContDiffAt ℝ 2 φ x := (hhar x hx).1
    have hg_diff : DifferentiableAt ℝ (∇ φ) x :=
      (hhar x hx).gradient.1.differentiableAt (by norm_num)
    have hev_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ y :=
      (hφ2.eventually (by norm_num)).mono fun y hy ↦ hy.differentiableAt (by norm_num)
    have hsym := TauCeti.isSymmetric_of_hasFDerivAt_gradient hev_diff hg_diff.hasFDerivAt
    have hgrad : HasGradientAt (fun y ↦ ⟪U, ∇ φ y⟫_ℝ) (fderiv ℝ (∇ φ) x U) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      refine ((innerSL ℝ U).hasFDerivAt.comp x hg_diff.hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, toDual_apply_apply]
      exact (hsym U w).symm
    rw [oseenResidual_def, (hhar x hx).gradient.2.self_of_nhds, Pi.zero_apply, smul_zero, neg_zero,
      zero_add, show (fun y ↦ -⟪U, ∇ φ y⟫_ℝ) = -fun y ↦ ⟪U, ∇ φ y⟫_ℝ from rfl,
      TauCeti.gradient_neg, hgrad.gradient, add_neg_cancel]

/-- **Harmonic potential flows solve the homogeneous Stokes system with zero pressure** ($U = 0$
specialization). -/
theorem isHomogeneousStokesOn_gradient_of_harmonicOnNhd {Ω : Set E} (ν : ℝ) {φ : E → ℝ}
    (hhar : HarmonicOnNhd φ Ω) :
    IsHomogeneousStokesOn Ω ν (∇ φ) 0 := by
  rw [← isHomogeneousOseenOn_zero_drift_iff]
  change IsHomogeneousOseenOn Ω ν 0 (∇ φ) (fun _ ↦ 0)
  simpa only [inner_zero_left, neg_zero] using
    isHomogeneousOseenOn_gradient_of_harmonicOnNhd ν 0 hhar

/-- Pointwise divergence of the identity radial dilation field $\mathrm{id}_E$ equals $\dim E$. -/
theorem pointwiseDiv_id (x : E) : pointwiseDiv (id : E → E) x = Module.finrank ℝ E := by
  rw [pointwiseDiv_apply]
  change LinearMap.trace ℝ E (fderiv ℝ (fun y : E ↦ y) x : E →ₗ[ℝ] E) = Module.finrank ℝ E
  rw [fderiv_fun_id]; simp [LinearMap.trace_id]

/-- On any nonempty subset $\Omega \subseteq E$ of a nontrivial space $E$, $u = \mathrm{id}_E$ fails
to solve the classical Oseen system for any forcing $f$ and pressure $p$
($\mathrm{div}\,u = \dim E \ge 1$). -/
theorem not_isClassicalOseenSolutionOn_id [Nontrivial E] {Ω : Set E} (hne : Ω.Nonempty)
    (ν : ℝ) (U : E) (f : E → E) (p : E → ℝ) :
    ¬ IsClassicalOseenSolutionOn Ω ν U f (id : E → E) p := by
  intro h
  obtain ⟨x, hx⟩ := hne
  have hdiv := h.pointwiseDiv_eq_zero hx
  rw [pointwiseDiv_id] at hdiv
  have hpos : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  linarith

/-- On any nonempty subset $\Omega \subseteq E$ of a nontrivial space $E$, $u = \mathrm{id}_E$ fails
to solve the classical Stokes system for any forcing $f$ and pressure $p$. -/
theorem not_isClassicalStokesSolutionOn_id [Nontrivial E] {Ω : Set E} (hne : Ω.Nonempty)
    (ν : ℝ) (f : E → E) (p : E → ℝ) : ¬ IsClassicalStokesSolutionOn Ω ν f (id : E → E) p := by
  rw [← isClassicalOseenSolutionOn_zero_drift_iff]
  exact not_isClassicalOseenSolutionOn_id hne ν 0 f p

/-- On any nonempty subset $\Omega \subseteq E$ of a nontrivial space $E$, $u = \mathrm{id}_E$ fails
to solve the homogeneous Oseen system for any pressure $p$ ($\mathrm{div}\,u = \dim E \ge 1$). -/
theorem not_isHomogeneousOseenOn_id [Nontrivial E] {Ω : Set E} (hne : Ω.Nonempty)
    (ν : ℝ) (U : E) (p : E → ℝ) : ¬ IsHomogeneousOseenOn Ω ν U (id : E → E) p := by
  rw [isHomogeneousOseenOn_iff]
  exact not_isClassicalOseenSolutionOn_id hne ν U 0 p

/-- On any nonempty subset $\Omega \subseteq E$ of a nontrivial space $E$, $u = \mathrm{id}_E$ fails
to solve the homogeneous Stokes system for any pressure $p$. -/
theorem not_isHomogeneousStokesOn_id [Nontrivial E] {Ω : Set E} (hne : Ω.Nonempty)
    (ν : ℝ) (p : E → ℝ) : ¬ IsHomogeneousStokesOn Ω ν (id : E → E) p := by
  rw [← isHomogeneousOseenOn_zero_drift_iff]; exact not_isHomogeneousOseenOn_id hne ν 0 p

/-- Non-constant solenoidal witness: the affine Couette shear flow $(x_0, x_1) \mapsto (x_1, 0)$
with zero pressure solves the homogeneous classical Stokes system on every subset of
$\mathbb{R}^2$. -/
theorem isHomogeneousStokesOn_planarShearVelocity_id
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (ν : ℝ) :
    IsHomogeneousStokesOn Ω ν (planarShearVelocity id) 0 := by
  rw [isHomogeneousStokesOn_iff, isClassicalStokesSolutionOn_iff]
  refine ⟨((contDiff_planarShearVelocity (n := ∞) contDiff_id).of_le (by simp)).contDiffOn,
    differentiableOn_const 0, fun _ _ ↦ pointwiseDiv_planarShearVelocity differentiableAt_id,
    fun x _ ↦ ?_⟩
  rw [stokesResidual_def, laplacian_planarShearVelocity_id,
    show (0 : EuclideanSpace ℝ (Fin 2) → ℝ) = fun _ ↦ (0 : ℝ) from rfl]
  simp [gradient]

end Operators

/-! ### Compact-support Oseen energy dissipation and whole-space uniqueness -/

section EnergyDissipation

private lemma eq_zero_of_const_hasCompactSupport {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] [Zero F]
    {g : E → F} (hconst : ∀ x, g x = g 0) (hcs : HasCompactSupport g) : g = 0 := by
  have hg0 : g 0 = 0 := by
    by_contra h0
    have hsub : (Set.univ : Set E) ⊆ tsupport g := fun x _ ↦
      subset_closure (by simpa [Function.mem_support, hconst x] using h0)
    exact noncompact_univ E (Set.eq_univ_of_univ_subset hsub ▸ hcs.isCompact)
  exact funext fun x ↦ by simp [hconst x, hg0]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- **$L^2(\mu)$-orthogonality of constant-drift convection.** For every compactly supported $C^1$
vector field $u : E \to E$ and constant drift vector $U \in E$,
$\int_E \langle D u(x)(U), u(x) \rangle \, d\mu(x) = 0$. -/
theorem integral_inner_fderiv_const_self_eq_zero {u : E → E} (U : E)
    (hu : ContDiff ℝ 1 u) (hucs : HasCompactSupport u) :
    ∫ x, ⟪fderiv ℝ u x U, u x⟫_ℝ ∂μ = 0 := by
  let φ : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖u x‖ ^ 2
  have hderiv : ∀ x, fderiv ℝ φ x U = ⟪fderiv ℝ u x U, u x⟫_ℝ := fun x ↦ by
    have hd : HasFDerivAt φ ((1 / 2 : ℝ) • (2 • (innerSL ℝ (u x)).comp (fderiv ℝ u x))) x :=
      (hu.differentiable one_ne_zero x).hasFDerivAt.norm_sq.const_mul (1 / 2 : ℝ)
    rw [hd.fderiv]; simp [real_inner_comm]
  simp_rw [← hderiv]
  exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
    (contDiff_const.mul (hu.norm_sq ℝ))
    (hucs.comp_left (g := fun v : E ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) (by simp)) U

/-- **$L^2(\mu)$-orthogonality of the pressure gradient.** For every compactly supported $C^1$
solenoidal vector field $u : E \to E$ and every $C^1$ scalar field $p : E \to \mathbb{R}$,
$\int_E \langle \nabla p(x), u(x) \rangle \, d\mu(x) = 0$. -/
theorem integral_inner_gradient_eq_zero_of_pointwiseDiv_eq_zero {u : E → E} {p : E → ℝ}
    (hu : ContDiff ℝ 1 u) (hp : ContDiff ℝ 1 p) (hucs : HasCompactSupport u)
    (hdiv : ∀ x, pointwiseDiv u x = 0) :
    ∫ x, ⟪∇ p x, u x⟫_ℝ ∂μ = 0 := by
  have hpt : ∀ x, pointwiseDiv (p • u) x = ⟪∇ p x, u x⟫_ℝ := fun x ↦ by
    rw [show p • u = fun y ↦ p y • u y from rfl,
      pointwiseDiv_smul (hp.differentiable one_ne_zero x) (hu.differentiable one_ne_zero x),
      hdiv x, mul_zero, add_zero]
  simp_rw [← hpt]
  exact integral_pointwiseDiv_eq_zero_of_hasCompactSupport (hp.smul hu) hucs.smul_left

private lemma neg_integral_inner_laplacian_self_eq {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) {u : E → E} (hu : ContDiff ℝ 2 u) (hucs : HasCompactSupport u) :
    -∫ x, ⟪Δ u x, u x⟫_ℝ ∂μ = ∑ i, ∫ x, ‖fderiv ℝ u x (b i)‖ ^ 2 ∂μ := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  let φ : E → ℝ := fun x ↦ ‖u x‖ ^ 2
  have hzero : ∫ x, Δ φ x ∂μ = 0 :=
    TauCeti.integral_laplacian_eq_zero_of_hasCompactSupport (hu.norm_sq ℝ)
      (hucs.comp_left (g := fun v : E ↦ ‖v‖ ^ 2) (by simp))
  have hint_dir : ∀ i, Integrable (fun x ↦ ‖fderiv ℝ u x (b i)‖ ^ 2) μ := fun i ↦
    (((hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2)
      |>.integrable_of_hasCompactSupport
        ((hucs.fderiv_apply (𝕜 := ℝ) (b i)).mono fun _ hx h ↦ hx (by simp [h]))
  have hint_sum : Integrable (fun x ↦ ∑ i, ‖fderiv ℝ u x (b i)‖ ^ 2) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hint_dir i
  have hint_lap : Integrable (fun x ↦ ⟪Δ u x, u x⟫_ℝ) μ :=
    (hu.continuous_laplacian.inner hu.continuous).integrable_of_hasCompactSupport
      (hucs.mono fun _ hx hux ↦ hx (by simp [hux]))
  simp_rw [show ∀ x, Δ φ x = 2 * ∑ i, ‖fderiv ℝ u x (b i)‖ ^ 2 + 2 * ⟪Δ u x, u x⟫_ℝ from
    fun x ↦ by rw [hu.contDiffAt.laplacian_norm_sq b, real_inner_comm]] at hzero
  rw [integral_add (hint_sum.const_mul 2) (hint_lap.const_mul 2), integral_const_mul,
    integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hint_dir i] at hzero
  linarith

/-- **Exact Oseen energy dissipation identity.** For any orthonormal basis $(b_i)$ of $E$, a
compactly supported $C^2$ solenoidal velocity field $u : E \to E$, and a $C^1$ pressure field
$p : E \to \mathbb{R}$,
$\int_E \langle \mathcal{O}_{\nu, U}(u, p)(x), u(x) \rangle \, d\mu(x) =
\nu \sum_i \int_E \|D u(x)(b_i)\|^2 \, d\mu(x)$. -/
theorem integral_inner_oseenResidual_self_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (ν : ℝ) (U : E) {u : E → E} {p : E → ℝ} (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p)
    (hucs : HasCompactSupport u) (hdiv : ∀ x, pointwiseDiv u x = 0) :
    ∫ x, ⟪oseenResidual ν U u p x, u x⟫_ℝ ∂μ =
      ν * ∑ i, ∫ x, ‖fderiv ℝ u x (b i)‖ ^ 2 ∂μ := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hint1 : Integrable (fun x ↦ ⟪-(ν • Δ u x), u x⟫_ℝ) μ :=
    ((continuous_const.smul hu.continuous_laplacian).neg.inner hu.continuous)
      |>.integrable_of_hasCompactSupport (hucs.mono fun _ hx hux ↦ hx (by simp [hux]))
  have hint2 : Integrable (fun x ↦ ⟪fderiv ℝ u x U, u x⟫_ℝ) μ :=
    (((hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const).inner hu.continuous)
      |>.integrable_of_hasCompactSupport (hucs.mono fun _ hx hux ↦ hx (by simp [hux]))
  have hint3 : Integrable (fun x ↦ ⟪∇ p x, u x⟫_ℝ) μ :=
    ((hp.continuous_gradient one_ne_zero).inner hu.continuous)
      |>.integrable_of_hasCompactSupport (hucs.mono fun _ hx hux ↦ hx (by simp [hux]))
  have hint12 : Integrable (fun x ↦ ⟪-(ν • Δ u x), u x⟫_ℝ + ⟪fderiv ℝ u x U, u x⟫_ℝ) μ :=
    hint1.add hint2
  simp_rw [show ∀ x, ⟪oseenResidual ν U u p x, u x⟫_ℝ =
      (⟪-(ν • Δ u x), u x⟫_ℝ + ⟪fderiv ℝ u x U, u x⟫_ℝ) + ⟪∇ p x, u x⟫_ℝ from
    fun x ↦ by simp [oseenResidual_def, inner_add_left]]
  rw [integral_add hint12 hint3, integral_add hint1 hint2,
    integral_inner_fderiv_const_self_eq_zero U hu1 hucs,
    integral_inner_gradient_eq_zero_of_pointwiseDiv_eq_zero hu1 hp hucs hdiv, add_zero, add_zero]
  have hlap : ∫ x, ⟪-(ν • Δ u x), u x⟫_ℝ ∂μ = ν * (-∫ x, ⟪Δ u x, u x⟫_ℝ ∂μ) := by
    simp_rw [inner_neg_left, real_inner_smul_left]
    rw [integral_neg, integral_const_mul, mul_neg]
  rw [hlap, neg_integral_inner_laplacian_self_eq b hu hucs]

/-- **Exact Stokes energy dissipation identity** ($U = 0$ specialization). -/
theorem integral_inner_stokesResidual_self_eq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (ν : ℝ) {u : E → E} {p : E → ℝ} (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p)
    (hucs : HasCompactSupport u) (hdiv : ∀ x, pointwiseDiv u x = 0) :
    ∫ x, ⟪stokesResidual ν u p x, u x⟫_ℝ ∂μ =
      ν * ∑ i, ∫ x, ‖fderiv ℝ u x (b i)‖ ^ 2 ∂μ := by
  simpa using integral_inner_oseenResidual_self_eq (μ := μ) b ν 0 hu hp hucs hdiv

/-- **Whole-space uniqueness for compactly supported classical Oseen solutions.** On a nontrivial
finite-dimensional real inner product space $E$ with $\nu > 0$, any compactly supported pair
$(u, p) \in C^2(E; E) \times C^1(E; \mathbb{R})$ with $\mathrm{div}\,u = 0$ and
$\mathcal{O}_{\nu, U}(u, p) = 0$ on $E$ satisfies $u = 0$ and $p = 0$. -/
theorem eq_zero_of_oseenResidual_eq_zero [Nontrivial E] {ν : ℝ} (hν : 0 < ν) (U : E)
    {u : E → E} {p : E → ℝ} (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p)
    (hucs : HasCompactSupport u) (hpcs : HasCompactSupport p)
    (hdiv : ∀ x, pointwiseDiv u x = 0) (hoseen : ∀ x, oseenResidual ν U u p x = 0) :
    u = 0 ∧ p = 0 := by
  let b := stdOrthonormalBasis ℝ E
  let μ₀ : Measure E := Measure.addHaar
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by norm_num)
  have hdiss := integral_inner_oseenResidual_self_eq (μ := μ₀) b ν U hu hp hucs hdiv
  have hlhs : ∫ x, ⟪oseenResidual ν U u p x, u x⟫_ℝ ∂μ₀ = 0 := by
    simp_rw [hoseen, inner_zero_left]; exact integral_zero _ _
  rw [hlhs] at hdiss
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    integral_nonneg fun x ↦ sq_nonneg ‖fderiv ℝ u x (b i)‖).mp
      ((mul_eq_zero.mp hdiss.symm).resolve_left hν.ne')
  have hfderiv_zero : ∀ x, fderiv ℝ u x = 0 := fun x ↦ by
    ext v; rw [← b.sum_repr v, map_sum, zero_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hcont : Continuous (fun y ↦ ‖fderiv ℝ u y (b i)‖ ^ 2) :=
      (((hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const).norm.pow 2)
    have hint : Integrable (fun y ↦ ‖fderiv ℝ u y (b i)‖ ^ 2) μ₀ :=
      hcont.integrable_of_hasCompactSupport
        ((hucs.fderiv_apply (𝕜 := ℝ) (b i)).comp_left (g := fun w : E ↦ ‖w‖ ^ 2) (by simp))
    have hae := (integral_eq_zero_iff_of_nonneg (fun y ↦ sq_nonneg _) hint).mp
      (hall_zero i (Finset.mem_univ i))
    have hsq : ‖fderiv ℝ u x (b i)‖ ^ 2 = 0 :=
      congrFun ((hcont.ae_eq_iff_eq μ₀ continuous_const).mp hae) x
    simp [norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)]
  have hu_eq : u = 0 := eq_zero_of_const_hasCompactSupport
    (fun x ↦ is_const_of_fderiv_eq_zero (hu.differentiable (by norm_num)) hfderiv_zero x 0) hucs
  have hp_fderiv : ∀ x, fderiv ℝ p x = 0 := fun x ↦ by
    have hres := hoseen x
    rw [oseenResidual_def, hu_eq, show (0 : E → E) = fun _ ↦ (0 : E) from rfl,
      laplacian_const] at hres
    simp only [smul_zero, neg_zero, fderiv_fun_const, Pi.zero_apply, zero_apply, add_zero,
      zero_add] at hres
    exact TauCeti.gradient_eq_zero_iff.mp hres
  exact ⟨hu_eq, eq_zero_of_const_hasCompactSupport
    (fun x ↦ is_const_of_fderiv_eq_zero (hp.differentiable one_ne_zero) hp_fderiv x 0) hpcs⟩

/-- **Whole-space uniqueness for compactly supported classical Stokes solutions.** -/
theorem eq_zero_of_stokesResidual_eq_zero [Nontrivial E] {ν : ℝ} (hν : 0 < ν)
    {u : E → E} {p : E → ℝ} (hu : ContDiff ℝ 2 u) (hp : ContDiff ℝ 1 p)
    (hucs : HasCompactSupport u) (hpcs : HasCompactSupport p)
    (hdiv : ∀ x, pointwiseDiv u x = 0) (hstokes : ∀ x, stokesResidual ν u p x = 0) :
    u = 0 ∧ p = 0 :=
  eq_zero_of_oseenResidual_eq_zero hν 0 hu hp hucs hpcs hdiv (fun x ↦ by simpa using hstokes x)

end EnergyDissipation

end TauCeti.PDE

end
