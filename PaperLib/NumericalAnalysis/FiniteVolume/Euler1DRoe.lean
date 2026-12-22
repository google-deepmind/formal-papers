/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CompressibleEuler
public import PaperLib.NumericalAnalysis.FiniteVolume.RoeSolver

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# One-Dimensional Ideal-Gas Compressible Euler Equations and Roe's Riemann Solver

This module develops the one-dimensional ideal-gas compressible Euler equations ($\gamma > 1$),
their canonical embedding into the three-dimensional compressible Euler PDE system
(`TauCeti.PDE.CompressibleEuler`), and Roe's (1981) approximate Riemann solver bridged to the
general Roe solver framework (`NumericalAnalysis.FiniteVolume.RoeSolver`). All results are proved
unconditionally under standard Lean axioms.

## Main definitions

* `NumericalAnalysis.FiniteVolume.euler1DPressure`,
  `NumericalAnalysis.FiniteVolume.euler1DPrimToCons`,
  `NumericalAnalysis.FiniteVolume.euler1DConsToPrim`,
  `NumericalAnalysis.FiniteVolume.euler1DFlux`,
  `NumericalAnalysis.FiniteVolume.euler1DIsPhysical`: 1D ideal-gas pressure, primitive/conservative
  variable transformations, physical flux, and physical admissibility.
* `NumericalAnalysis.FiniteVolume.embed1DTo3D`: canonical embedding of 1D conservative states
  $(\rho, \rho u, \rho E)$ into 3D states $(\rho, \rho u, 0, 0, \rho E)$.
* `NumericalAnalysis.FiniteVolume.euler1DRoeSpeed`,
  `NumericalAnalysis.FiniteVolume.euler1DRoeEnthalpy`,
  `NumericalAnalysis.FiniteVolume.euler1DRoeSoundSpeedSq`,
  `NumericalAnalysis.FiniteVolume.euler1DRoeSoundSpeed`: Roe square-root-averaged velocity, total
  specific enthalpy, and acoustic speed.
* `NumericalAnalysis.FiniteVolume.euler1DRoeWaveSpeeds`,
  `NumericalAnalysis.FiniteVolume.euler1DRoeWaveStrengths`,
  `NumericalAnalysis.FiniteVolume.euler1DRoeRightEigenvectors`,
  `NumericalAnalysis.FiniteVolume.euler1DRoeMatrix`,
  `NumericalAnalysis.FiniteVolume.euler1DRoeDissip`,
  `NumericalAnalysis.FiniteVolume.euler1DRoeFlux`: Roe characteristic wave speeds, wave strengths,
  right eigenvectors, Jacobian matrix, numerical dissipation, and numerical flux.

## Main results

* `NumericalAnalysis.FiniteVolume.pressure_euler1DPrimToCons`,
  `NumericalAnalysis.FiniteVolume.euler1DPrimToCons_consToPrim`,
  `NumericalAnalysis.FiniteVolume.euler1DConsToPrim_primToCons`,
  `NumericalAnalysis.FiniteVolume.isPhysical_euler1DPrimToCons_iff`,
  `NumericalAnalysis.FiniteVolume.euler1DFlux_primToCons`: mutual-inverse primitive/conservative
  identities, admissibility equivalence, and primitive flux formula.
* `NumericalAnalysis.FiniteVolume.embed1DTo3D_primToCons`,
  `NumericalAnalysis.FiniteVolume.embed1DTo3D_consToPrim`,
  `NumericalAnalysis.FiniteVolume.pressure_embed1DTo3D`,
  `NumericalAnalysis.FiniteVolume.isPhysical_embed1DTo3D_iff`,
  `NumericalAnalysis.FiniteVolume.eulerFlux_zero_embed1DTo3D`,
  `NumericalAnalysis.FiniteVolume.isClassicalEulerSolution_embed1DTo3D`: exact 1D-to-3D
  compatibility and lifting of smooth 1D classical solutions to 3D classical Euler solutions.
* `NumericalAnalysis.FiniteVolume.euler1DRoeSoundSpeedSq_pos`: strict positivity of the Roe
  squared sound speed $\tilde{c}^2 > 0$ between arbitrary physically admissible states.
* `NumericalAnalysis.FiniteVolume.sum_euler1DRoeWaveStrengths_smul_rightEigenvector`,
  `NumericalAnalysis.FiniteVolume.euler1DRoeMatrix_mulVec_sub`,
  `NumericalAnalysis.FiniteVolume.sum_euler1DRoeWaveStrengths_mul_speed_smul_rightEigenvector`,
  `NumericalAnalysis.FiniteVolume.isConservativeRoeMatrix_euler1DRoeMatrix`: exact Roe state and
  Rankine–Hugoniot flux jump decompositions (Property U / Toro's Property (C)).
* `NumericalAnalysis.FiniteVolume.euler1DRoeFlux_eq_left_of_nonneg`,
  `NumericalAnalysis.FiniteVolume.euler1DRoeFlux_eq_right_of_nonpos`: supersonic upwind reductions
  of the 1D Euler Roe numerical flux.

## References

* P. L. Roe, *Approximate Riemann solvers, parameter vectors, and difference schemes*,
  J. Comput. Phys. **43** (1981), no. 2, 357–372, `doi:10.1016/0021-9991(81)90128-5`.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, `doi:10.1017/cbo9780511791253`.
* E. Godlewski and P.-A. Raviart, *Numerical Approximation of Hyperbolic Systems of Conservation
  Laws*, Springer, New York, 1996, `doi:10.1007/978-1-4612-0713-9`.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 3rd ed., Springer,
  Berlin–Heidelberg, 2010, `doi:10.1007/978-3-642-04048-1`.
* E. F. Toro, *Riemann Solvers and Numerical Methods for Fluid Dynamics*, 3rd ed., Springer,
  Berlin–Heidelberg, 2009, `doi:10.1007/b79761`.
* Abhisek Ganguly, Santosh Ansumali, Sauro Succi, *Kinetic-based regularization: Learning
  spatial derivatives and PDE applications*, arXiv:2603.06380 (2026) (source licensed under CC
  BY 4.0).
-/

public section
noncomputable section

namespace NumericalAnalysis.FiniteVolume

open Matrix

/-! ### 1. 1D Ideal-Gas State, Primitive/Conservative Maps, and Physical Flux -/

section StateAndFlux1D

/-- Ideal-gas pressure $p = (\gamma - 1)\bigl(\rho E - \frac{(\rho u)^2}{2\rho}\bigr)$ for a 1D
conservative state $Q = (\rho, \rho u, \rho E)$. -/
@[expose] def euler1DPressure (γ : ℝ) (Q : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (Q 2 - (Q 1) ^ 2 / (2 * Q 0))

/-- Map from 1D primitive variables $V = (\rho, u, p)$ to conservative variables
$Q = (\rho, \rho u, \rho E)$. -/
@[expose] def euler1DPrimToCons (γ : ℝ) (V : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![V 0, V 0 * V 1, V 2 / (γ - 1) + V 0 * (V 1) ^ 2 / 2]

/-- Map from 1D conservative variables $Q = (\rho, \rho u, \rho E)$ to primitive variables
$V = (\rho, u, p)$. -/
@[expose] def euler1DConsToPrim (γ : ℝ) (Q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Q 0, Q 1 / Q 0, euler1DPressure γ Q]

/-- One-dimensional ideal-gas compressible Euler flux
$f(Q) = \bigl(\rho u, \frac{(\rho u)^2}{\rho} + p, (\rho E + p)\frac{\rho u}{\rho}\bigr)$. -/
@[expose] def euler1DFlux (γ : ℝ) (Q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let p := euler1DPressure γ Q
  ![Q 1, Q 1 * Q 1 / Q 0 + p, (Q 2 + p) * Q 1 / Q 0]

/-- Physical admissibility predicate for a 1D ideal-gas state: $\gamma > 1$, $\rho > 0$, and
$p > 0$. -/
@[expose] def euler1DIsPhysical (γ : ℝ) (Q : Fin 3 → ℝ) : Prop :=
  1 < γ ∧ 0 < Q 0 ∧ 0 < euler1DPressure γ Q

section
variable (γ : ℝ) (Q V : Fin 3 → ℝ)

theorem euler1DPressure_def :
    euler1DPressure γ Q = (γ - 1) * (Q 2 - (Q 1) ^ 2 / (2 * Q 0)) := rfl

theorem euler1DPrimToCons_def :
    euler1DPrimToCons γ V = ![V 0, V 0 * V 1, V 2 / (γ - 1) + V 0 * (V 1) ^ 2 / 2] := rfl

theorem euler1DConsToPrim_def :
    euler1DConsToPrim γ Q = ![Q 0, Q 1 / Q 0, euler1DPressure γ Q] := rfl

theorem euler1DFlux_def :
    euler1DFlux γ Q = ![Q 1, Q 1 * Q 1 / Q 0 + euler1DPressure γ Q,
      (Q 2 + euler1DPressure γ Q) * Q 1 / Q 0] := rfl

theorem euler1DIsPhysical_def :
    euler1DIsPhysical γ Q = (1 < γ ∧ 0 < Q 0 ∧ 0 < euler1DPressure γ Q) := rfl

@[simp, grind =] theorem euler1DIsPhysical_iff :
    euler1DIsPhysical γ Q ↔ 1 < γ ∧ 0 < Q 0 ∧ 0 < euler1DPressure γ Q := Iff.rfl

@[simp, grind =] theorem euler1DPrimToCons_zero : euler1DPrimToCons γ V 0 = V 0 := rfl

@[simp, grind =] theorem euler1DPrimToCons_one : euler1DPrimToCons γ V 1 = V 0 * V 1 := rfl

@[simp, grind =] theorem euler1DPrimToCons_two :
    euler1DPrimToCons γ V 2 = V 2 / (γ - 1) + V 0 * (V 1) ^ 2 / 2 := rfl

@[simp, grind =] theorem euler1DConsToPrim_zero : euler1DConsToPrim γ Q 0 = Q 0 := rfl

@[simp, grind =] theorem euler1DConsToPrim_one : euler1DConsToPrim γ Q 1 = Q 1 / Q 0 := rfl

@[simp, grind =] theorem euler1DConsToPrim_two :
    euler1DConsToPrim γ Q 2 = euler1DPressure γ Q := rfl
end

/-- Recovering pressure after mapping primitive variables $V = (\rho, u, p)$ to conservative
variables whenever $\gamma \neq 1$ and $\rho \neq 0$. -/
theorem pressure_euler1DPrimToCons {γ : ℝ} {V : Fin 3 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    euler1DPressure γ (euler1DPrimToCons γ V) = V 2 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hke : (V 0 * V 1) ^ 2 / (2 * V 0) = V 0 * (V 1) ^ 2 / 2 := by
    field_simp [hρ]
  rw [euler1DPressure_def, euler1DPrimToCons_zero, euler1DPrimToCons_one,
    euler1DPrimToCons_two, hke, add_sub_cancel_right]
  exact mul_div_cancel₀ (V 2) hγ1

/-- Left-inverse identity: `euler1DPrimToCons γ (euler1DConsToPrim γ Q) = Q` for
$\gamma \neq 1$ and $\rho \neq 0$. -/
theorem euler1DPrimToCons_consToPrim {γ : ℝ} {Q : Fin 3 → ℝ} (hγ : γ ≠ 1) (hρ : Q 0 ≠ 0) :
    euler1DPrimToCons γ (euler1DConsToPrim γ Q) = Q := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i
  fin_cases i
  · exact euler1DPrimToCons_zero _ _
  · simp only [Fin.mk_one, euler1DPrimToCons_one, euler1DConsToPrim_zero, euler1DConsToPrim_one]
    exact mul_div_cancel₀ (Q 1) hρ
  · simp only [Fin.reduceFinMk, euler1DPrimToCons_two, euler1DConsToPrim_two,
      euler1DConsToPrim_zero, euler1DConsToPrim_one, euler1DPressure_def]
    field_simp [hρ, hγ1]
    ring

/-- Right-inverse identity: `euler1DConsToPrim γ (euler1DPrimToCons γ V) = V` for
$\gamma \neq 1$ and $\rho \neq 0$. -/
theorem euler1DConsToPrim_primToCons {γ : ℝ} {V : Fin 3 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    euler1DConsToPrim γ (euler1DPrimToCons γ V) = V := by
  ext i
  fin_cases i <;> simp [mul_div_cancel_left₀ _ hρ, pressure_euler1DPrimToCons hγ hρ]

/-- A 1D primitive state $V = (\rho, u, p)$ is physically admissible iff
$\gamma > 1$, $\rho > 0$, and $p > 0$. -/
theorem isPhysical_euler1DPrimToCons_iff {γ : ℝ} {V : Fin 3 → ℝ} :
    euler1DIsPhysical γ (euler1DPrimToCons γ V) ↔ 1 < γ ∧ 0 < V 0 ∧ 0 < V 2 := by
  constructor
  · rintro ⟨hγ, hρ, hp⟩
    rw [euler1DPrimToCons_zero] at hρ
    rw [pressure_euler1DPrimToCons (ne_of_gt hγ) (ne_of_gt hρ)] at hp
    exact ⟨hγ, hρ, hp⟩
  · rintro ⟨hγ, hρ, hp⟩
    exact ⟨hγ, hρ, by rwa [pressure_euler1DPrimToCons (ne_of_gt hγ) (ne_of_gt hρ)]⟩

/-- Primitive-variable formula for the 1D Euler flux $(\rho u, \rho u^2 + p, u(\rho E + p))$. -/
theorem euler1DFlux_primToCons {γ ρ u p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    euler1DFlux γ (euler1DPrimToCons γ ![ρ, u, p]) =
      ![ρ * u, ρ * u ^ 2 + p, u * (euler1DPrimToCons γ ![ρ, u, p] 2 + p)] := by
  have hp := pressure_euler1DPrimToCons (V := ![ρ, u, p]) hγ hρ
  rw [euler1DFlux_def, hp]
  ext i
  fin_cases i
  · rfl
  · simp only [Fin.mk_one, euler1DPrimToCons_one, euler1DPrimToCons_zero,
      Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [hρ]
  · simp only [Fin.reduceFinMk, euler1DPrimToCons_one, euler1DPrimToCons_zero,
      Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.tail_cons,
      Matrix.head_cons]
    field_simp [hρ]

end StateAndFlux1D

/-! ### 2. Canonical Embedding into the 3D Compressible Euler Equations -/

section Embed3D

/-- Canonical embedding of a 1D conservative state $(\rho, \rho u, \rho E)$ into a 3D
conservative state $(\rho, \rho u, 0, 0, \rho E)$. -/
@[expose] def embed1DTo3D (Q : Fin 3 → ℝ) : Fin 5 → ℝ := ![Q 0, Q 1, 0, 0, Q 2]

section
variable (Q : Fin 3 → ℝ)
theorem embed1DTo3D_def : embed1DTo3D Q = ![Q 0, Q 1, 0, 0, Q 2] := rfl

@[simp, grind =] theorem embed1DTo3D_zero : embed1DTo3D Q 0 = Q 0 := rfl

@[simp, grind =] theorem embed1DTo3D_one : embed1DTo3D Q 1 = Q 1 := rfl

@[simp, grind =] theorem embed1DTo3D_two : embed1DTo3D Q 2 = 0 := rfl

@[simp, grind =] theorem embed1DTo3D_three : embed1DTo3D Q 3 = 0 := rfl

@[simp, grind =] theorem embed1DTo3D_four : embed1DTo3D Q 4 = Q 2 := rfl
end

/-- Compatibility of `embed1DTo3D` with primitive-to-conservative conversion. -/
theorem embed1DTo3D_primToCons (γ : ℝ) (V : Fin 3 → ℝ) :
    embed1DTo3D (euler1DPrimToCons γ V) =
      TauCeti.PDE.CompressibleEuler.primToCons γ ![V 0, V 1, 0, 0, V 2] := by
  ext i
  fin_cases i <;> simp [euler1DPrimToCons_def]

/-- Compatibility of `embed1DTo3D` with conservative-to-primitive conversion. -/
theorem embed1DTo3D_consToPrim (γ : ℝ) (Q : Fin 3 → ℝ) :
    embed1DTo3D (euler1DConsToPrim γ Q) =
      TauCeti.PDE.CompressibleEuler.consToPrim γ (embed1DTo3D Q) := by
  rw [TauCeti.PDE.CompressibleEuler.consToPrim_def, TauCeti.PDE.CompressibleEuler.pressure_def,
    TauCeti.PDE.CompressibleEuler.kineticEnergy_def]
  ext i
  fin_cases i <;> simp [euler1DConsToPrim_def, euler1DPressure_def]

/-- Exact pressure bridge between `TauCeti.PDE.CompressibleEuler.pressure` and
`euler1DPressure`. -/
theorem pressure_embed1DTo3D (γ : ℝ) (Q : Fin 3 → ℝ) :
    TauCeti.PDE.CompressibleEuler.pressure γ (embed1DTo3D Q) = euler1DPressure γ Q := by
  rw [TauCeti.PDE.CompressibleEuler.pressure_def,
    TauCeti.PDE.CompressibleEuler.kineticEnergy_def, euler1DPressure_def]
  simp

/-- Physical admissibility of `embed1DTo3D Q` in 3D is equivalent to `euler1DIsPhysical γ Q`. -/
theorem isPhysical_embed1DTo3D_iff (γ : ℝ) (Q : Fin 3 → ℝ) :
    TauCeti.PDE.CompressibleEuler.IsPhysical γ (embed1DTo3D Q) ↔ euler1DIsPhysical γ Q := by
  rw [TauCeti.PDE.CompressibleEuler.isPhysical_iff, pressure_embed1DTo3D, euler1DIsPhysical_iff,
    embed1DTo3D_zero]

/-- Exact $x$-directional flux bridge:
`eulerFlux γ (embed1DTo3D Q) 0 = embed1DTo3D (euler1DFlux γ Q)`. -/
theorem eulerFlux_zero_embed1DTo3D (γ : ℝ) (Q : Fin 3 → ℝ) :
    TauCeti.PDE.CompressibleEuler.eulerFlux γ (embed1DTo3D Q) 0 =
      embed1DTo3D (euler1DFlux γ Q) := by
  rw [TauCeti.PDE.CompressibleEuler.eulerFlux_zero, pressure_embed1DTo3D, euler1DFlux_def]
  ext i
  fin_cases i <;> simp

private lemma differentiableAt_embed1DTo3D {f : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) :
    DifferentiableAt ℝ (fun r ↦ embed1DTo3D (f r)) s := by
  rw [differentiableAt_pi] at hf ⊢
  intro i
  fin_cases i
  · simpa [embed1DTo3D_def] using hf 0
  · simpa [embed1DTo3D_def] using hf 1
  · simp
  · simp
  · simpa [embed1DTo3D_def] using hf 2

private lemma deriv_embed1DTo3D {f : ℝ → Fin 3 → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) :
    deriv (fun r ↦ embed1DTo3D (f r)) s = embed1DTo3D (deriv f s) := by
  have h1 : ∀ i : Fin 5, DifferentiableAt ℝ (fun r ↦ embed1DTo3D (f r) i) s :=
    differentiableAt_pi.mp (differentiableAt_embed1DTo3D hf)
  have h2 : ∀ i : Fin 3, DifferentiableAt ℝ (fun r ↦ f r i) s :=
    differentiableAt_pi.mp hf
  rw [deriv_pi h1, deriv_pi h2]
  ext i
  fin_cases i <;> simp

private lemma embed1DTo3D_add (a b : Fin 3 → ℝ) :
    embed1DTo3D (a + b) = embed1DTo3D a + embed1DTo3D b := by
  ext i
  fin_cases i <;> simp

private lemma embed1DTo3D_zero_vec : embed1DTo3D 0 = 0 := by
  ext i
  fin_cases i <;> simp

/-- **1D-to-3D classical Euler solution bridge**: if $Q(x, t)$ is physically admissible and
satisfies $\partial_t Q + \partial_x f(Q) = 0$ everywhere on $\mathbb{R} \times \mathbb{R}$, then
$(x, t) \mapsto \mathrm{embed1DTo3D}(Q(x_0, t))$ is an exact classical solution of the 3D
compressible Euler equations on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem isClassicalEulerSolution_embed1DTo3D {γ : ℝ} {Q : ℝ → ℝ → (Fin 3 → ℝ)}
    (hphys : ∀ x t, euler1DIsPhysical γ (Q x t))
    (hdt : ∀ x t, DifferentiableAt ℝ (fun s ↦ Q x s) t)
    (hdx : ∀ x t, DifferentiableAt ℝ (fun s ↦ euler1DFlux γ (Q s t)) x)
    (hpde : ∀ x t, deriv (fun s ↦ Q x s) t + deriv (fun s ↦ euler1DFlux γ (Q s t)) x = 0) :
    TauCeti.PDE.CompressibleEuler.IsClassicalEulerSolution
      γ (fun (x : Fin 3 → ℝ) (t : ℝ) ↦ embed1DTo3D (Q (x 0) t)) Set.univ := by
  intro x t _
  have hfn0 : (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
      (embed1DTo3D (Q ((Function.update x 0 s) 0) t)) 0) =
      fun s ↦ embed1DTo3D (euler1DFlux γ (Q s t)) := by
    ext s i
    simp only [Function.update_self]
    rw [eulerFlux_zero_embed1DTo3D]
  have hfn_trans (j : Fin 3) (hj : j ≠ 0) :
      (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
        (embed1DTo3D (Q ((Function.update x j s) 0) t)) j) =
      fun _ ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ (embed1DTo3D (Q (x 0) t)) j := by
    ext s i
    rw [Function.update_of_ne hj.symm]
  have hfn1 := hfn_trans 1 (by decide)
  have hfn2 := hfn_trans 2 (by decide)
  refine ⟨(isPhysical_embed1DTo3D_iff γ (Q (x 0) t)).mpr (hphys (x 0) t),
    differentiableAt_embed1DTo3D (hdt (x 0) t), ?_, ?_⟩
  · intro j
    fin_cases j
    · change DifferentiableAt ℝ (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
        (embed1DTo3D (Q ((Function.update x 0 s) 0) t)) 0) (x 0)
      rw [hfn0]
      exact differentiableAt_embed1DTo3D (hdx (x 0) t)
    · change DifferentiableAt ℝ (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
        (embed1DTo3D (Q ((Function.update x 1 s) 0) t)) 1) (x 1)
      rw [hfn1]
      exact differentiableAt_const _
    · change DifferentiableAt ℝ (fun s ↦ TauCeti.PDE.CompressibleEuler.eulerFlux γ
        (embed1DTo3D (Q ((Function.update x 2 s) 0) t)) 2) (x 2)
      rw [hfn2]
      exact differentiableAt_const _
  · rw [Fin.sum_univ_three, deriv_embed1DTo3D (hdt (x 0) t)]
    dsimp only
    rw [hfn0, hfn1, hfn2,
      deriv_embed1DTo3D (hdx (x 0) t), deriv_const, deriv_const, add_zero, add_zero,
      ← embed1DTo3D_add, hpde (x 0) t, embed1DTo3D_zero_vec]

end Embed3D

/-! ### 3. Roe (1981) Approximate Riemann Solver for 1D Ideal-Gas Euler -/

section Roe1D

/-- Roe square-root-averaged velocity
$\tilde{u} = \frac{\sqrt{\rho_L} u_L + \sqrt{\rho_R} u_R}{\sqrt{\rho_L} + \sqrt{\rho_R}}$. -/
@[expose] def euler1DRoeSpeed (qL qR : Fin 3 → ℝ) : ℝ :=
  let sL := Real.sqrt (qL 0)
  let sR := Real.sqrt (qR 0)
  (sL * (qL 1 / qL 0) + sR * (qR 1 / qR 0)) / (sL + sR)

/-- Roe square-root-averaged total specific enthalpy
$\tilde{H} = \frac{\sqrt{\rho_L} H_L + \sqrt{\rho_R} H_R}{\sqrt{\rho_L} + \sqrt{\rho_R}}$
with $H = (\rho E + p)/\rho$. -/
@[expose] def euler1DRoeEnthalpy (γ : ℝ) (qL qR : Fin 3 → ℝ) : ℝ :=
  let sL := Real.sqrt (qL 0)
  let sR := Real.sqrt (qR 0)
  let HL := (qL 2 + euler1DPressure γ qL) / qL 0
  let HR := (qR 2 + euler1DPressure γ qR) / qR 0
  (sL * HL + sR * HR) / (sL + sR)

/-- Roe squared sound speed $\tilde{c}^2 = (\gamma - 1)(\tilde{H} - \frac{1}{2}\tilde{u}^2)$. -/
@[expose] def euler1DRoeSoundSpeedSq (γ : ℝ) (qL qR : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (euler1DRoeEnthalpy γ qL qR - (euler1DRoeSpeed qL qR) ^ 2 / 2)

/-- Roe acoustic speed $\tilde{c} = \sqrt{\tilde{c}^2}$. -/
@[expose] def euler1DRoeSoundSpeed (γ : ℝ) (qL qR : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (euler1DRoeSoundSpeedSq γ qL qR)

/-- Roe characteristic wave speeds $(\tilde{u} - \tilde{c}, \tilde{u}, \tilde{u} + \tilde{c})$. -/
@[expose] def euler1DRoeWaveSpeeds (γ : ℝ) (qL qR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let uTilde := euler1DRoeSpeed qL qR
  let cTilde := euler1DRoeSoundSpeed γ qL qR
  ![uTilde - cTilde, uTilde, uTilde + cTilde]

/-- Roe characteristic wave strengths $(\tilde{\alpha}_0, \tilde{\alpha}_1, \tilde{\alpha}_2)$
decomposing $q_R - q_L$ along `euler1DRoeRightEigenvectors γ qL qR`. -/
@[expose] def euler1DRoeWaveStrengths (γ : ℝ) (qL qR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let uTilde := euler1DRoeSpeed qL qR
  let HTilde := euler1DRoeEnthalpy γ qL qR
  let cTildeSq := euler1DRoeSoundSpeedSq γ qL qR
  let cTilde := euler1DRoeSoundSpeed γ qL qR
  let d0 := qR 0 - qL 0
  let d1 := qR 1 - qL 1
  let d2 := qR 2 - qL 2
  let a1 := (γ - 1) / cTildeSq * (d0 * (HTilde - uTilde ^ 2) + uTilde * d1 - d2)
  let a0 := (d0 * (uTilde + cTilde) - d1 - cTilde * a1) / (2 * cTilde)
  let a2 := d0 - a0 - a1
  ![a0, a1, a2]

/-- Right eigenvectors $\tilde{r}_0, \tilde{r}_1, \tilde{r}_2 \in \mathbb{R}^3$ of the 1D Roe
Jacobian matrix. -/
@[expose] def euler1DRoeRightEigenvectors (γ : ℝ) (qL qR : Fin 3 → ℝ) : Fin 3 → Fin 3 → ℝ :=
  let uTilde := euler1DRoeSpeed qL qR
  let HTilde := euler1DRoeEnthalpy γ qL qR
  let cTilde := euler1DRoeSoundSpeed γ qL qR
  ![![1, uTilde - cTilde, HTilde - uTilde * cTilde],
    ![1, uTilde, uTilde ^ 2 / 2],
    ![1, uTilde + cTilde, HTilde + uTilde * cTilde]]

/-- Roe $3 \times 3$ Jacobian matrix $\overline{A}(q_L, q_R)$ evaluated at the Roe-averaged
velocity $\tilde{u}$ and enthalpy $\tilde{H}$. -/
@[expose] def euler1DRoeMatrix (γ : ℝ) (qL qR : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := euler1DRoeSpeed qL qR
  let H := euler1DRoeEnthalpy γ qL qR
  let α := γ - 1
  Matrix.of ![
    ![0, 1, 0],
    ![(α - 2) * u ^ 2 / 2, (2 - α) * u, α],
    ![u * (α * u ^ 2 / 2 - H), H - α * u ^ 2, γ * u]
  ]

/-- Roe characteristic numerical dissipation
$\frac{1}{2} \sum_{k=0}^{2} \tilde{\alpha}_k |\tilde{\lambda}_k| \tilde{r}_k$. -/
@[expose] def euler1DRoeDissip (γ : ℝ) (qL qR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (1 / 2 : ℝ) • ∑ k : Fin 3,
    (euler1DRoeWaveStrengths γ qL qR k * |euler1DRoeWaveSpeeds γ qL qR k|) •
      euler1DRoeRightEigenvectors γ qL qR k

/-- Roe approximate Riemann solver numerical flux for the 1D compressible Euler equations,
instantiating `NumericalAnalysis.FiniteVolume.roeWaveFlux`. -/
@[expose] def euler1DRoeFlux (γ : ℝ) (qL qR : Fin 3 → ℝ) : Fin 3 → ℝ :=
  roeWaveFlux (euler1DFlux γ) (euler1DRoeWaveStrengths γ qL qR)
    (euler1DRoeWaveSpeeds γ qL qR) (euler1DRoeRightEigenvectors γ qL qR) qL qR

section
variable (γ : ℝ) (qL qR : Fin 3 → ℝ)

theorem euler1DRoeSpeed_def :
    euler1DRoeSpeed qL qR =
      let sL := Real.sqrt (qL 0)
      let sR := Real.sqrt (qR 0)
      (sL * (qL 1 / qL 0) + sR * (qR 1 / qR 0)) / (sL + sR) := rfl

theorem euler1DRoeEnthalpy_def :
    euler1DRoeEnthalpy γ qL qR =
      let sL := Real.sqrt (qL 0)
      let sR := Real.sqrt (qR 0)
      let HL := (qL 2 + euler1DPressure γ qL) / qL 0
      let HR := (qR 2 + euler1DPressure γ qR) / qR 0
      (sL * HL + sR * HR) / (sL + sR) := rfl

theorem euler1DRoeSoundSpeedSq_def :
    euler1DRoeSoundSpeedSq γ qL qR =
      (γ - 1) * (euler1DRoeEnthalpy γ qL qR - (euler1DRoeSpeed qL qR) ^ 2 / 2) := rfl

theorem euler1DRoeSoundSpeed_def :
    euler1DRoeSoundSpeed γ qL qR = Real.sqrt (euler1DRoeSoundSpeedSq γ qL qR) := rfl

theorem euler1DRoeWaveSpeeds_def :
    euler1DRoeWaveSpeeds γ qL qR =
      ![euler1DRoeSpeed qL qR - euler1DRoeSoundSpeed γ qL qR,
        euler1DRoeSpeed qL qR,
        euler1DRoeSpeed qL qR + euler1DRoeSoundSpeed γ qL qR] := rfl

@[simp, grind =] theorem euler1DRoeWaveSpeeds_zero :
    euler1DRoeWaveSpeeds γ qL qR 0 =
      euler1DRoeSpeed qL qR - euler1DRoeSoundSpeed γ qL qR := rfl

@[simp, grind =] theorem euler1DRoeWaveSpeeds_one :
    euler1DRoeWaveSpeeds γ qL qR 1 = euler1DRoeSpeed qL qR := rfl

@[simp, grind =] theorem euler1DRoeWaveSpeeds_two :
    euler1DRoeWaveSpeeds γ qL qR 2 =
      euler1DRoeSpeed qL qR + euler1DRoeSoundSpeed γ qL qR := rfl

theorem euler1DRoeRightEigenvectors_def :
    euler1DRoeRightEigenvectors γ qL qR =
      let uTilde := euler1DRoeSpeed qL qR
      let HTilde := euler1DRoeEnthalpy γ qL qR
      let cTilde := euler1DRoeSoundSpeed γ qL qR
      ![![1, uTilde - cTilde, HTilde - uTilde * cTilde],
        ![1, uTilde, uTilde ^ 2 / 2],
        ![1, uTilde + cTilde, HTilde + uTilde * cTilde]] := rfl

@[simp, grind =] theorem euler1DRoeRightEigenvectors_zero :
    euler1DRoeRightEigenvectors γ qL qR 0 =
      ![1, euler1DRoeSpeed qL qR - euler1DRoeSoundSpeed γ qL qR,
        euler1DRoeEnthalpy γ qL qR - euler1DRoeSpeed qL qR * euler1DRoeSoundSpeed γ qL qR] := rfl

@[simp, grind =] theorem euler1DRoeRightEigenvectors_one :
    euler1DRoeRightEigenvectors γ qL qR 1 =
      ![1, euler1DRoeSpeed qL qR, (euler1DRoeSpeed qL qR) ^ 2 / 2] := rfl

@[simp, grind =] theorem euler1DRoeRightEigenvectors_two :
    euler1DRoeRightEigenvectors γ qL qR 2 =
      ![1, euler1DRoeSpeed qL qR + euler1DRoeSoundSpeed γ qL qR,
        euler1DRoeEnthalpy γ qL qR + euler1DRoeSpeed qL qR * euler1DRoeSoundSpeed γ qL qR] := rfl

theorem euler1DRoeMatrix_def :
    euler1DRoeMatrix γ qL qR =
      let u := euler1DRoeSpeed qL qR
      let H := euler1DRoeEnthalpy γ qL qR
      let α := γ - 1
      Matrix.of ![
        ![0, 1, 0],
        ![(α - 2) * u ^ 2 / 2, (2 - α) * u, α],
        ![u * (α * u ^ 2 / 2 - H), H - α * u ^ 2, γ * u]
      ] := rfl

theorem euler1DRoeDissip_def :
    euler1DRoeDissip γ qL qR =
      let sL := Real.sqrt (qL 0); let sR := Real.sqrt (qR 0); let sSum := sL + sR
      let uL := qL 1 / qL 0; let uR := qR 1 / qR 0
      let uTilde := (sL * uL + sR * uR) / sSum
      let HL := (qL 2 + euler1DPressure γ qL) / qL 0
      let HR := (qR 2 + euler1DPressure γ qR) / qR 0
      let HTilde := (sL * HL + sR * HR) / sSum
      let cTildeSq := (γ - 1) * (HTilde - uTilde ^ 2 / 2)
      let cTilde := Real.sqrt cTildeSq
      let d0 := qR 0 - qL 0; let d1 := qR 1 - qL 1; let d2 := qR 2 - qL 2
      let a1 := (γ - 1) / cTildeSq * (d0 * (HTilde - uTilde ^ 2) + uTilde * d1 - d2)
      let a0 := (d0 * (uTilde + cTilde) - d1 - cTilde * a1) / (2 * cTilde)
      let a2 := d0 - a0 - a1
      (1 / 2 : ℝ) •
        (|uTilde - cTilde| • a0 • ![1, uTilde - cTilde, HTilde - uTilde * cTilde] +
         |uTilde| • a1 • ![1, uTilde, uTilde ^ 2 / 2] +
         |uTilde + cTilde| • a2 • ![1, uTilde + cTilde, HTilde + uTilde * cTilde]) := by
  rw [euler1DRoeDissip, Fin.sum_univ_three]
  simp only [euler1DRoeWaveStrengths, euler1DRoeWaveSpeeds, euler1DRoeRightEigenvectors,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, smul_smul]
  rw [mul_comm _ |euler1DRoeSpeed qL qR - euler1DRoeSoundSpeed γ qL qR|,
    mul_comm _ |euler1DRoeSpeed qL qR|,
    mul_comm _ |euler1DRoeSpeed qL qR + euler1DRoeSoundSpeed γ qL qR|]
  simp only [euler1DRoeSpeed, euler1DRoeEnthalpy, euler1DRoeSoundSpeedSq, euler1DRoeSoundSpeed]

theorem euler1DRoeFlux_def :
    euler1DRoeFlux γ qL qR =
      roeWaveFlux (euler1DFlux γ) (euler1DRoeWaveStrengths γ qL qR)
        (euler1DRoeWaveSpeeds γ qL qR) (euler1DRoeRightEigenvectors γ qL qR) qL qR := rfl

/-- Expression of `euler1DRoeFlux` as central arithmetic flux minus `euler1DRoeDissip`. -/
theorem euler1DRoeFlux_eq_sub_dissip :
    euler1DRoeFlux γ qL qR =
      (1 / 2 : ℝ) • (euler1DFlux γ qL + euler1DFlux γ qR) - euler1DRoeDissip γ qL qR := by
  rw [euler1DRoeFlux_def, roeWaveFlux_def, smul_sub, euler1DRoeDissip]
end

private lemma euler1D_energy_eq_pressure_add_ke {γ : ℝ} {q : Fin 3 → ℝ}
    (hγ1 : γ - 1 ≠ 0) (hρ : q 0 ≠ 0) :
    q 2 = euler1DPressure γ q / (γ - 1) + (q 1) ^ 2 / (2 * q 0) := by
  rw [euler1DPressure_def]
  field_simp [hγ1, hρ]
  ring

/-- Strict positivity of the Roe squared sound speed $\tilde{c}^2 > 0$ between any two physically
admissible 1D ideal-gas states. -/
theorem euler1DRoeSoundSpeedSq_pos {γ : ℝ} {qL qR : Fin 3 → ℝ}
    (hqL : euler1DIsPhysical γ qL) (hqR : euler1DIsPhysical γ qR) :
    0 < euler1DRoeSoundSpeedSq γ qL qR := by
  rcases hqL with ⟨hγ, hρL, hpL⟩
  rcases hqR with ⟨_, hρR, hpR⟩
  set sL := Real.sqrt (qL 0)
  set sR := Real.sqrt (qR 0)
  have hsL_pos : 0 < sL := Real.sqrt_pos.mpr hρL
  have hsR_pos : 0 < sR := Real.sqrt_pos.mpr hρR
  have hsSum : sL + sR ≠ 0 := ne_of_gt (add_pos hsL_pos hsR_pos)
  have hρL_ne : qL 0 ≠ 0 := ne_of_gt hρL
  have hρR_ne : qR 0 ≠ 0 := ne_of_gt hρR
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hγ)
  have hsL_sq : sL ^ 2 = qL 0 := Real.sq_sqrt (le_of_lt hρL)
  have hsR_sq : sR ^ 2 = qR 0 := Real.sq_sqrt (le_of_lt hρR)
  have hid : euler1DRoeSoundSpeedSq γ qL qR =
      γ * (sL * euler1DPressure γ qL / qL 0 + sR * euler1DPressure γ qR / qR 0) / (sL + sR) +
        (γ - 1) * sL * sR * (qL 1 / qL 0 - qR 1 / qR 0) ^ 2 / (2 * (sL + sR) ^ 2) := by
    rw [euler1DRoeSoundSpeedSq_def, euler1DRoeEnthalpy_def, euler1DRoeSpeed_def]
    change (γ - 1) * ((sL * ((qL 2 + euler1DPressure γ qL) / qL 0) +
        sR * ((qR 2 + euler1DPressure γ qR) / qR 0)) / (sL + sR) -
      ((sL * (qL 1 / qL 0) + sR * (qR 1 / qR 0)) / (sL + sR)) ^ 2 / 2) = _
    rw [euler1D_energy_eq_pressure_add_ke hγ1 hρL_ne,
      euler1D_energy_eq_pressure_add_ke hγ1 hρR_ne]
    field_simp [hsSum, hρL_ne, hρR_ne, hγ1]
    rw [← hsL_sq, ← hsR_sq]
    ring
  rw [hid]
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hγ_sub : 0 < γ - 1 := sub_pos.mpr hγ
  have ht1 : 0 < γ * (sL * euler1DPressure γ qL / qL 0 + sR * euler1DPressure γ qR / qR 0) /
      (sL + sR) := by positivity
  have ht2 : 0 ≤ (γ - 1) * sL * sR * (qL 1 / qL 0 - qR 1 / qR 0) ^ 2 /
      (2 * (sL + sR) ^ 2) := by positivity
  linarith

/-- Vanishing of Roe wave strengths on identical states $q_L = q_R = q$. -/
@[simp, grind =] theorem euler1DRoeWaveStrengths_self (γ : ℝ) (q : Fin 3 → ℝ) (k : Fin 3) :
    euler1DRoeWaveStrengths γ q q k = 0 := by
  fin_cases k <;> simp [euler1DRoeWaveStrengths]

/-- Vanishing of `euler1DRoeDissip` on identical states $q_L = q_R = q$. -/
@[simp, grind =] theorem euler1DRoeDissip_self (γ : ℝ) (q : Fin 3 → ℝ) :
    euler1DRoeDissip γ q q = 0 := by
  simp [euler1DRoeDissip]

/-- Consistency of the 1D Euler Roe flux on identical states:
`euler1DRoeFlux γ q q = euler1DFlux γ q`. -/
@[simp, grind =] theorem euler1DRoeFlux_self (γ : ℝ) (q : Fin 3 → ℝ) :
    euler1DRoeFlux γ q q = euler1DFlux γ q :=
  roeWaveFlux_self (euler1DFlux γ) (euler1DRoeWaveStrengths_self γ q)
    (euler1DRoeRightEigenvectors γ q q) q

/-- Exact Roe state jump decomposition:
$\sum_{k=0}^2 \tilde{\alpha}_k \tilde{r}_k = q_R - q_L$. -/
theorem sum_euler1DRoeWaveStrengths_smul_rightEigenvector {γ : ℝ} {qL qR : Fin 3 → ℝ}
    (hc : 0 < euler1DRoeSoundSpeedSq γ qL qR) :
    ∑ k : Fin 3,
        euler1DRoeWaveStrengths γ qL qR k • euler1DRoeRightEigenvectors γ qL qR k =
      qR - qL := by
  set uT := euler1DRoeSpeed qL qR
  set HT := euler1DRoeEnthalpy γ qL qR
  set cSq := euler1DRoeSoundSpeedSq γ qL qR
  set cT := euler1DRoeSoundSpeed γ qL qR
  set d0 := qR 0 - qL 0
  set d1 := qR 1 - qL 1
  set d2 := qR 2 - qL 2
  set a1 := (γ - 1) / cSq * (d0 * (HT - uT ^ 2) + uT * d1 - d2)
  set a0 := (d0 * (uT + cT) - d1 - cT * a1) / (2 * cT)
  set a2 := d0 - a0 - a1
  have hcT_ne : cT ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  have hcSq_ne : cSq ≠ 0 := ne_of_gt hc
  have hcSq_eq : cSq = (γ - 1) * (HT - uT ^ 2 / 2) := rfl
  rw [Fin.sum_univ_three]
  ext i
  fin_cases i
  · change a0 * 1 + a1 * 1 + a2 * 1 = d0
    simp only [a2]
    ring
  · change a0 * (uT - cT) + a1 * uT + a2 * (uT + cT) = d1
    simp only [a2, a0]
    field_simp [hcT_ne]
    ring
  · change a0 * (HT - uT * cT) + a1 * (uT ^ 2 / 2) + a2 * (HT + uT * cT) = d2
    simp only [a2, a0, a1]
    field_simp [hcT_ne, hcSq_ne]
    rw [hcSq_eq]
    ring

private lemma euler1DRoeMatrix_mulVec_rightEigenvector {γ : ℝ} {qL qR : Fin 3 → ℝ}
    (hc : 0 < euler1DRoeSoundSpeedSq γ qL qR) (k : Fin 3) :
    (euler1DRoeMatrix γ qL qR).mulVec (euler1DRoeRightEigenvectors γ qL qR k) =
      euler1DRoeWaveSpeeds γ qL qR k • euler1DRoeRightEigenvectors γ qL qR k := by
  have hcSq : (euler1DRoeSoundSpeed γ qL qR) ^ 2 =
      (γ - 1) * (euler1DRoeEnthalpy γ qL qR - (euler1DRoeSpeed qL qR) ^ 2 / 2) :=
    Real.sq_sqrt (le_of_lt hc)
  ext i
  fin_cases k <;> fin_cases i <;>
    simp only [euler1DRoeMatrix, euler1DRoeRightEigenvectors, euler1DRoeWaveSpeeds,
      Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  · ring
  · linear_combination (norm := ring) -hcSq
  · linear_combination (norm := ring) -euler1DRoeSpeed qL qR * hcSq
  · ring
  · ring
  · ring
  · ring
  · linear_combination (norm := ring) -hcSq
  · linear_combination (norm := ring) -euler1DRoeSpeed qL qR * hcSq

/-- Exact Rankine–Hugoniot jump consistency of the Roe Jacobian matrix:
$\overline{A}(q_L, q_R)(q_R - q_L) = f(q_R) - f(q_L)$ whenever $\rho_L, \rho_R > 0$ and
$\gamma \neq 1$. -/
theorem euler1DRoeMatrix_mulVec_sub {γ : ℝ} {qL qR : Fin 3 → ℝ}
    (hqL : 0 < qL 0) (hqR : 0 < qR 0) (hγ : γ ≠ 1) :
    (euler1DRoeMatrix γ qL qR).mulVec (qR - qL) = euler1DFlux γ qR - euler1DFlux γ qL := by
  set sL := Real.sqrt (qL 0)
  set sR := Real.sqrt (qR 0)
  have hsSum : sL + sR ≠ 0 := ne_of_gt (add_pos (Real.sqrt_pos.mpr hqL) (Real.sqrt_pos.mpr hqR))
  have hρL_ne : qL 0 ≠ 0 := ne_of_gt hqL
  have hρR_ne : qR 0 ≠ 0 := ne_of_gt hqR
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hsL_sq : sL ^ 2 = qL 0 := Real.sq_sqrt (le_of_lt hqL)
  have hsR_sq : sR ^ 2 = qR 0 := Real.sq_sqrt (le_of_lt hqR)
  set uT := (sL * (qL 1 / qL 0) + sR * (qR 1 / qR 0)) / (sL + sR)
  set pL := (γ - 1) * (qL 2 - (qL 1) ^ 2 / (2 * qL 0))
  set pR := (γ - 1) * (qR 2 - (qR 1) ^ 2 / (2 * qR 0))
  set HT := (sL * ((qL 2 + pL) / qL 0) + sR * ((qR 2 + pR) / qR 0)) / (sL + sR)
  ext i
  fin_cases i
  · simp [euler1DRoeMatrix, euler1DFlux, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · simp only [euler1DRoeMatrix, euler1DRoeSpeed, euler1DRoeEnthalpy, euler1DFlux,
      euler1DPressure, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Pi.sub_apply]
    change ((γ - 1 - 2) * uT ^ 2 / 2) * (qR 0 - qL 0) +
        ((2 - (γ - 1)) * uT) * (qR 1 - qL 1) + (γ - 1) * (qR 2 - qL 2) =
      (qR 1 * qR 1 / qR 0 + pR) - (qL 1 * qL 1 / qL 0 + pL)
    simp only [uT, pL, pR]
    field_simp [hsSum, hρL_ne, hρR_ne]
    rw [← hsL_sq, ← hsR_sq]
    ring
  · simp only [euler1DRoeMatrix, euler1DRoeSpeed, euler1DRoeEnthalpy, euler1DFlux,
      euler1DPressure, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.of_apply,
      Pi.sub_apply]
    change (uT * ((γ - 1) * uT ^ 2 / 2 - HT)) * (qR 0 - qL 0) +
        (HT - (γ - 1) * uT ^ 2) * (qR 1 - qL 1) + (γ * uT) * (qR 2 - qL 2) =
      (qR 2 + pR) * qR 1 / qR 0 - (qL 2 + pL) * qL 1 / qL 0
    simp only [HT, uT, pL, pR]
    field_simp [hsSum, hρL_ne, hρR_ne, hγ1]
    rw [← hsL_sq, ← hsR_sq]
    ring

/-- **Roe Property U (Rankine–Hugoniot jump identity)**:
$\sum_{k=0}^2 \tilde{\alpha}_k \tilde{\lambda}_k \tilde{r}_k = f(q_R) - f(q_L)$
whenever $\rho_L, \rho_R > 0$, $\gamma \neq 1$, and $\tilde{c}^2 > 0$. -/
theorem sum_euler1DRoeWaveStrengths_mul_speed_smul_rightEigenvector
    {γ : ℝ} {qL qR : Fin 3 → ℝ}
    (hqL : 0 < qL 0) (hqR : 0 < qR 0) (hγ : γ ≠ 1)
    (hc : 0 < euler1DRoeSoundSpeedSq γ qL qR) :
    ∑ k : Fin 3,
        (euler1DRoeWaveStrengths γ qL qR k * euler1DRoeWaveSpeeds γ qL qR k) •
          euler1DRoeRightEigenvectors γ qL qR k =
      euler1DFlux γ qR - euler1DFlux γ qL := by
  have h1 : ∀ k : Fin 3,
      (euler1DRoeWaveStrengths γ qL qR k * euler1DRoeWaveSpeeds γ qL qR k) •
        euler1DRoeRightEigenvectors γ qL qR k =
      euler1DRoeWaveStrengths γ qL qR k •
        (euler1DRoeMatrix γ qL qR).mulVec (euler1DRoeRightEigenvectors γ qL qR k) := by
    intro k
    rw [euler1DRoeMatrix_mulVec_rightEigenvector hc k, smul_smul]
  simp_rw [h1, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  rw [sum_euler1DRoeWaveStrengths_smul_rightEigenvector hc]
  exact euler1DRoeMatrix_mulVec_sub hqL hqR hγ

/-- `euler1DRoeMatrix γ` satisfies Toro's Property (C) (`IsConservativeRoeMatrix`) for
`euler1DFlux γ` on the physical ideal-gas domain $\{Q \mid \mathrm{euler1DIsPhysical}\,\gamma\,Q\}$
whenever $\gamma > 1$. -/
theorem isConservativeRoeMatrix_euler1DRoeMatrix {γ : ℝ} (hγ : 1 < γ) :
    IsConservativeRoeMatrix (euler1DFlux γ) (euler1DRoeMatrix γ)
      {Q | euler1DIsPhysical γ Q} := by
  intro qL hqL qR hqR
  exact euler1DRoeMatrix_mulVec_sub hqL.2.1 hqR.2.1 (ne_of_gt hγ)

/-- **Supersonic right-going upwind reduction**: when $\tilde{u} - \tilde{c} \ge 0$ (so all three
Roe characteristic speeds are nonnegative), `euler1DRoeFlux γ qL qR = euler1DFlux γ qL`. -/
theorem euler1DRoeFlux_eq_left_of_nonneg {γ : ℝ} {qL qR : Fin 3 → ℝ}
    (hqL : 0 < qL 0) (hqR : 0 < qR 0) (hγ : γ ≠ 1)
    (hc : 0 < euler1DRoeSoundSpeedSq γ qL qR)
    (h0 : 0 ≤ euler1DRoeSpeed qL qR - euler1DRoeSoundSpeed γ qL qR) :
    euler1DRoeFlux γ qL qR = euler1DFlux γ qL := by
  have hc_nonneg : 0 ≤ euler1DRoeSoundSpeed γ qL qR := Real.sqrt_nonneg _
  have habs : ∀ k : Fin 3,
      |euler1DRoeWaveSpeeds γ qL qR k| = euler1DRoeWaveSpeeds γ qL qR k := by
    intro k
    fin_cases k
    · exact abs_of_nonneg h0
    · exact abs_of_nonneg (by dsimp; linarith)
    · exact abs_of_nonneg (by dsimp; linarith)
  rw [euler1DRoeFlux_def, roeWaveFlux_def]
  simp_rw [habs]
  rw [sum_euler1DRoeWaveStrengths_mul_speed_smul_rightEigenvector hqL hqR hγ hc]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- **Supersonic left-going upwind reduction**: when $\tilde{u} + \tilde{c} \le 0$ (so all three
Roe characteristic speeds are nonpositive), `euler1DRoeFlux γ qL qR = euler1DFlux γ qR`. -/
theorem euler1DRoeFlux_eq_right_of_nonpos {γ : ℝ} {qL qR : Fin 3 → ℝ}
    (hqL : 0 < qL 0) (hqR : 0 < qR 0) (hγ : γ ≠ 1)
    (hc : 0 < euler1DRoeSoundSpeedSq γ qL qR)
    (h2 : euler1DRoeSpeed qL qR + euler1DRoeSoundSpeed γ qL qR ≤ 0) :
    euler1DRoeFlux γ qL qR = euler1DFlux γ qR := by
  have hc_nonneg : 0 ≤ euler1DRoeSoundSpeed γ qL qR := Real.sqrt_nonneg _
  have habs : ∀ k : Fin 3,
      |euler1DRoeWaveSpeeds γ qL qR k| = -euler1DRoeWaveSpeeds γ qL qR k := by
    intro k
    fin_cases k
    · exact abs_of_nonpos (by dsimp; linarith)
    · exact abs_of_nonpos (by dsimp; linarith)
    · exact abs_of_nonpos h2
  rw [euler1DRoeFlux_def, roeWaveFlux_def]
  simp_rw [habs, mul_neg, neg_smul, Finset.sum_neg_distrib]
  rw [sum_euler1DRoeWaveStrengths_mul_speed_smul_rightEigenvector hqL hqR hγ hc]
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
  ring

/-- **Sod shock-tube non-vacuity witness**: for $\gamma = 7/5$, left state $(\rho_L, u_L, p_L) =
(1, 0, 1)$, and right state $(\rho_R, u_R, p_R) = (1/8, 0, 1/10)$, both conservative states are
physically admissible, $\tilde{c}^2 > 0$, $q_L \ne q_R$, and Roe's exact Rankine–Hugoniot jump
identity holds. -/
theorem euler1DRoe_sod_witness :
    let γ : ℝ := 7 / 5
    let qL := euler1DPrimToCons γ ![1, 0, 1]
    let qR := euler1DPrimToCons γ ![1 / 8, 0, 1 / 10]
    euler1DIsPhysical γ qL ∧ euler1DIsPhysical γ qR ∧
      0 < euler1DRoeSoundSpeedSq γ qL qR ∧ qL ≠ qR ∧
      ∑ k : Fin 3,
          (euler1DRoeWaveStrengths γ qL qR k * euler1DRoeWaveSpeeds γ qL qR k) •
            euler1DRoeRightEigenvectors γ qL qR k =
        euler1DFlux γ qR - euler1DFlux γ qL := by
  intro γ qL qR
  have hqL : euler1DIsPhysical γ qL := isPhysical_euler1DPrimToCons_iff.mpr (by norm_num)
  have hqR : euler1DIsPhysical γ qR := isPhysical_euler1DPrimToCons_iff.mpr (by norm_num)
  have hc : 0 < euler1DRoeSoundSpeedSq γ qL qR := euler1DRoeSoundSpeedSq_pos hqL hqR
  have hne : qL ≠ qR := by
    intro h
    have h0 := congrFun h 0
    simp [qL, qR] at h0
  exact ⟨hqL, hqR, hc, hne,
    sum_euler1DRoeWaveStrengths_mul_speed_smul_rightEigenvector
      hqL.2.1 hqR.2.1 (by norm_num) hc⟩

/-- Non-tautology witness: the zero conservative state is not physically admissible in 1D. -/
theorem not_euler1DIsPhysical_zero : ¬ euler1DIsPhysical (7 / 5) 0 := by
  rintro ⟨_, hρ, _⟩
  exact lt_irrefl 0 hρ

end Roe1D

end NumericalAnalysis.FiniteVolume
