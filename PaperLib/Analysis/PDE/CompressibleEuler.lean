module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Three-Dimensional Ideal-Gas Compressible Euler Equations and Exact Vortex Solutions

Analytical and algebraic infrastructure for the 3D ideal-gas compressible Euler equations
($\gamma > 1$): conservative and primitive states on $\mathbb{R}^5$, directional and normal fluxes,
exact normal flux Jacobian Fréchet derivative and hyperbolic eigenstructure on unit normals,
multidimensional space-time ALE Rusanov numerical fluxes, and exact classical solutions (stationary
pressure-balanced density profiles and the Galilean-invariant 3D Shu-type isentropic vortex).

## Main declarations

* States & fluxes: `density`, `momentum`, `totalEnergy`, `velocity`, `kineticEnergy`, `pressure`,
  `soundSpeed`, `totalEnthalpy`, `IsPhysical`, `primToCons`, `consToPrim`, `eulerFlux`,
  `normalFlux`.
* Hyperbolicity: `normalFluxJacobian`, `hasFDerivAt_normalFlux`, `eulerEigenvalues`,
  `eulerRightEigenvectors`, `normalFluxJacobian_mulVec_eulerRightEigenvectors`,
  `linearIndependent_eulerRightEigenvectors`, `exists_orthonormal_tangent_completion`,
  `exists_hyperbolic_eigenbasis`, `aleWaveSpeed_max_eq`.
* ALE Rusanov: `spaceTimeFlux`, `aleRusanovFlux`, `aleRusanovFlux_self`,
  `aleRusanovFlux_antisymm`, `eulerAleWaveSpeed`, `eulerAleMaxSpeed`, `eulerAleRusanov_self`,
  `eulerAleRusanov_antisymm`.
* Exact solutions: `IsClassicalEulerSolution`, `stationaryDensityState`,
  `stationaryDensityState_isClassicalEulerSolution`, `shuVortex`, `shuVortex_isPhysical`,
  `shuVortex_isClassicalEulerSolution`, and active/negative witnesses.

## References

* Itamar Giron, Shmuel Balberg, Menahem Krief, *Solutions of the imploding shock problem in a
  medium with varying density*, arXiv:2106.04971 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section
noncomputable section
namespace TauCeti.PDE.CompressibleEuler
open Matrix

/-! ### 1. Ideal-gas conservative state, primitive variables, and Euler fluxes -/

section StateAndFlux

/-- Mass density $\rho = Q_0$ of a conservative state $Q$. -/
def density (Q : Fin 5 → ℝ) : ℝ := Q 0

/-- Three-dimensional momentum vector $(\rho u, \rho v, \rho w)$ of $Q$. -/
def momentum (Q : Fin 5 → ℝ) : Fin 3 → ℝ := ![Q 1, Q 2, Q 3]

/-- Total energy density $\rho E = Q_4$ of $Q$. -/
def totalEnergy (Q : Fin 5 → ℝ) : ℝ := Q 4

/-- Fluid velocity vector $(u, v, w) = (Q_1 / Q_0, Q_2 / Q_0, Q_3 / Q_0)$ of $Q$. -/
def velocity (Q : Fin 5 → ℝ) : Fin 3 → ℝ := ![Q 1 / Q 0, Q 2 / Q 0, Q 3 / Q 0]

/-- Kinetic energy density $\frac{1}{2} \rho \|\mathbf{u}\|^2 = (Q_1^2 + Q_2^2 + Q_3^2)/(2 Q_0)$. -/
def kineticEnergy (Q : Fin 5 → ℝ) : ℝ := ((Q 1) ^ 2 + (Q 2) ^ 2 + (Q 3) ^ 2) / (2 * Q 0)

/-- Ideal-gas pressure $p = (\gamma - 1)(\rho E - \frac{1}{2} \rho \|\mathbf{u}\|^2)$. -/
def pressure (γ : ℝ) (Q : Fin 5 → ℝ) : ℝ := (γ - 1) * (Q 4 - kineticEnergy Q)

/-- Acoustic speed $c = \sqrt{\gamma p / \rho}$ of a conservative ideal-gas state $Q$. -/
def soundSpeed (γ : ℝ) (Q : Fin 5 → ℝ) : ℝ := Real.sqrt (γ * pressure γ Q / Q 0)

/-- Specific total enthalpy $H = (\rho E + p) / \rho$ of a conservative ideal-gas state $Q$. -/
def totalEnthalpy (γ : ℝ) (Q : Fin 5 → ℝ) : ℝ := (Q 4 + pressure γ Q) / Q 0

/-- Physical admissibility predicate for a 3D ideal-gas state: $\gamma > 1$, $\rho > 0$, $p > 0$. -/
def IsPhysical (γ : ℝ) (Q : Fin 5 → ℝ) : Prop := 1 < γ ∧ 0 < Q 0 ∧ 0 < pressure γ Q

section
variable (γ : ℝ) (Q V : Fin 5 → ℝ) (n : Fin 3 → ℝ)
theorem density_def : density Q = Q 0 := rfl

theorem momentum_def : momentum Q = ![Q 1, Q 2, Q 3] := rfl

theorem totalEnergy_def : totalEnergy Q = Q 4 := rfl

theorem velocity_def : velocity Q = ![Q 1 / Q 0, Q 2 / Q 0, Q 3 / Q 0] := rfl

theorem kineticEnergy_def : kineticEnergy Q = ((Q 1) ^ 2 + (Q 2) ^ 2 + (Q 3) ^ 2) / (2 * Q 0) := rfl

theorem pressure_def : pressure γ Q = (γ - 1) * (Q 4 - kineticEnergy Q) := rfl

theorem soundSpeed_def : soundSpeed γ Q = Real.sqrt (γ * pressure γ Q / Q 0) := rfl

theorem totalEnthalpy_def : totalEnthalpy γ Q = (Q 4 + pressure γ Q) / Q 0 := rfl

@[simp, grind =] theorem momentum_zero : momentum Q 0 = Q 1 := rfl

@[simp, grind =] theorem momentum_one : momentum Q 1 = Q 2 := rfl

@[simp, grind =] theorem momentum_two : momentum Q 2 = Q 3 := rfl

@[simp, grind =] theorem velocity_zero : velocity Q 0 = Q 1 / Q 0 := rfl

@[simp, grind =] theorem velocity_one : velocity Q 1 = Q 2 / Q 0 := rfl

@[simp, grind =] theorem velocity_two : velocity Q 2 = Q 3 / Q 0 := rfl

/-- The sound speed is always nonnegative. -/
theorem soundSpeed_nonneg : 0 ≤ soundSpeed γ Q := Real.sqrt_nonneg _
end

section
variable {γ : ℝ} {Q : Fin 5 → ℝ}
@[simp, grind =] theorem isPhysical_iff :
    IsPhysical γ Q ↔ 1 < γ ∧ 0 < Q 0 ∧ 0 < pressure γ Q := Iff.rfl

theorem IsPhysical.one_lt_gamma (h : IsPhysical γ Q) : 1 < γ := h.1

theorem IsPhysical.density_pos (h : IsPhysical γ Q) : 0 < Q 0 := h.2.1

theorem IsPhysical.pressure_pos (h : IsPhysical γ Q) : 0 < pressure γ Q := h.2.2

theorem IsPhysical.density_ne_zero (h : IsPhysical γ Q) : Q 0 ≠ 0 := ne_of_gt h.density_pos

theorem IsPhysical.gamma_pos (h : IsPhysical γ Q) : 0 < γ := lt_trans zero_lt_one h.one_lt_gamma

theorem IsPhysical.gamma_sub_one_pos (h : IsPhysical γ Q) : 0 < γ - 1 := sub_pos.mpr h.one_lt_gamma

theorem IsPhysical.gamma_ne_one (h : IsPhysical γ Q) : γ ≠ 1 := ne_of_gt h.one_lt_gamma

/-- Every physically admissible ideal-gas state has strictly positive sound speed. -/
theorem soundSpeed_pos (hQ : IsPhysical γ Q) : 0 < soundSpeed γ Q :=
  Real.sqrt_pos.mpr (div_pos (mul_pos hQ.gamma_pos hQ.pressure_pos) hQ.density_pos)

/-- Square of the acoustic speed on any physically admissible state. -/
theorem soundSpeed_sq (hQ : IsPhysical γ Q) : (soundSpeed γ Q) ^ 2 = γ * pressure γ Q / Q 0 :=
  Real.sq_sqrt (le_of_lt (div_pos (mul_pos hQ.gamma_pos hQ.pressure_pos) hQ.density_pos))

/-- Thermodynamic enthalpy identity $H = c^2 / (\gamma - 1) + \frac{1}{2} \|\mathbf{u}\|^2$
for every physically admissible ideal-gas state. -/
theorem totalEnthalpy_eq (hQ : IsPhysical γ Q) :
    totalEnthalpy γ Q = (soundSpeed γ Q) ^ 2 / (γ - 1) + (velocity Q ⬝ᵥ velocity Q) / 2 := by
  have hρ := hQ.density_ne_zero; have hγ := ne_of_gt hQ.gamma_sub_one_pos
  rw [totalEnthalpy_def, soundSpeed_sq hQ, pressure_def, kineticEnergy_def]
  simp only [dotProduct, Fin.sum_univ_three, velocity_zero, velocity_one, velocity_two]
  field_simp [hρ, hγ]; ring
end

/-- Map from primitive variables $V = (\rho, u, v, w, p)$ to conservative variables $Q$. -/
def primToCons (γ : ℝ) (V : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![V 0, V 0 * V 1, V 0 * V 2, V 0 * V 3,
    V 4 / (γ - 1) + V 0 * ((V 1) ^ 2 + (V 2) ^ 2 + (V 3) ^ 2) / 2]

/-- Map from conservative variables $Q$ to primitive variables $V = (\rho, u, v, w, p)$. -/
def consToPrim (γ : ℝ) (Q : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![Q 0, Q 1 / Q 0, Q 2 / Q 0, Q 3 / Q 0, pressure γ Q]

section
variable (γ : ℝ) (Q V : Fin 5 → ℝ)
theorem primToCons_def :
    primToCons γ V = ![V 0, V 0 * V 1, V 0 * V 2, V 0 * V 3,
      V 4 / (γ - 1) + V 0 * ((V 1) ^ 2 + (V 2) ^ 2 + (V 3) ^ 2) / 2] := rfl

theorem consToPrim_def :
    consToPrim γ Q = ![Q 0, Q 1 / Q 0, Q 2 / Q 0, Q 3 / Q 0, pressure γ Q] := rfl

@[simp, grind =] theorem primToCons_zero : primToCons γ V 0 = V 0 := rfl

@[simp, grind =] theorem primToCons_one : primToCons γ V 1 = V 0 * V 1 := rfl

@[simp, grind =] theorem primToCons_two : primToCons γ V 2 = V 0 * V 2 := rfl

@[simp, grind =] theorem primToCons_three : primToCons γ V 3 = V 0 * V 3 := rfl

@[simp, grind =] theorem primToCons_four :
    primToCons γ V 4 = V 4 / (γ - 1) + V 0 * ((V 1) ^ 2 + (V 2) ^ 2 + (V 3) ^ 2) / 2 := rfl

@[simp, grind =] theorem consToPrim_zero : consToPrim γ Q 0 = Q 0 := rfl

@[simp, grind =] theorem consToPrim_one : consToPrim γ Q 1 = Q 1 / Q 0 := rfl

@[simp, grind =] theorem consToPrim_two : consToPrim γ Q 2 = Q 2 / Q 0 := rfl

@[simp, grind =] theorem consToPrim_three : consToPrim γ Q 3 = Q 3 / Q 0 := rfl

@[simp, grind =] theorem consToPrim_four : consToPrim γ Q 4 = pressure γ Q := rfl

@[simp, grind =] theorem density_primToCons : density (primToCons γ V) = V 0 := rfl
end

theorem velocity_primToCons {γ : ℝ} {V : Fin 5 → ℝ} (hρ : V 0 ≠ 0) :
    velocity (primToCons γ V) = ![V 1, V 2, V 3] := by ext i; fin_cases i <;> simp [hρ]

theorem kineticEnergy_primToCons {γ : ℝ} {V : Fin 5 → ℝ} (hρ : V 0 ≠ 0) :
    kineticEnergy (primToCons γ V) = V 0 * ((V 1) ^ 2 + (V 2) ^ 2 + (V 3) ^ 2) / 2 := by
  rw [kineticEnergy_def]; simp only [primToCons_zero, primToCons_one, primToCons_two,
    primToCons_three]; field_simp [hρ]

theorem pressure_primToCons {γ : ℝ} {V : Fin 5 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    pressure γ (primToCons γ V) = V 4 := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  rw [pressure_def, kineticEnergy_primToCons hρ, primToCons_four]; field_simp [hγ1]; ring

/-- Left-inverse identity: `primToCons γ (consToPrim γ Q) = Q` for $\gamma \neq 1, \rho \neq 0$. -/
theorem primToCons_consToPrim {γ : ℝ} {Q : Fin 5 → ℝ} (hγ : γ ≠ 1) (hρ : Q 0 ≠ 0) :
    primToCons γ (consToPrim γ Q) = Q := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  ext i; fin_cases i <;>
    simp [consToPrim_def, pressure_def, kineticEnergy_def] <;> field_simp [hρ, hγ1]; ring

/-- Right-inverse identity: `consToPrim γ (primToCons γ V) = V` for $\gamma \neq 1, \rho \neq 0$. -/
theorem consToPrim_primToCons {γ : ℝ} {V : Fin 5 → ℝ} (hγ : γ ≠ 1) (hρ : V 0 ≠ 0) :
    consToPrim γ (primToCons γ V) = V := by
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hρ, pressure_primToCons hγ hρ]

/-- A primitive state $V = (\rho, u, v, w, p)$ is physically admissible iff
$\gamma > 1$, $\rho > 0$, and $p > 0$. -/
theorem isPhysical_primToCons_iff {γ : ℝ} {V : Fin 5 → ℝ} :
    IsPhysical γ (primToCons γ V) ↔ 1 < γ ∧ 0 < V 0 ∧ 0 < V 4 := by
  constructor
  · rintro ⟨hγ, hρ, hp⟩; rw [primToCons_zero] at hρ
    rw [pressure_primToCons (ne_of_gt hγ) (ne_of_gt hρ)] at hp; exact ⟨hγ, hρ, hp⟩
  · rintro ⟨hγ, hρ, hp⟩; exact ⟨hγ, hρ, by rwa [pressure_primToCons (ne_of_gt hγ) (ne_of_gt hρ)]⟩

/-- Directional Euler fluxes $f_1(Q), f_2(Q), f_3(Q) \in \mathbb{R}^5$ in conservative variables. -/
def eulerFlux (γ : ℝ) (Q : Fin 5 → ℝ) : Fin 3 → Fin 5 → ℝ :=
  let p := pressure γ Q
  ![![Q 1, Q 1 * Q 1 / Q 0 + p, Q 1 * Q 2 / Q 0, Q 1 * Q 3 / Q 0, (Q 4 + p) * Q 1 / Q 0],
    ![Q 2, Q 2 * Q 1 / Q 0, Q 2 * Q 2 / Q 0 + p, Q 2 * Q 3 / Q 0, (Q 4 + p) * Q 2 / Q 0],
    ![Q 3, Q 3 * Q 1 / Q 0, Q 3 * Q 2 / Q 0, Q 3 * Q 3 / Q 0 + p, (Q 4 + p) * Q 3 / Q 0]]

/-- Normal Euler flux $F_n(Q) = \sum_{j=0}^{2} n_j f_j(Q)$ in direction $n \in \mathbb{R}^3$. -/
def normalFlux (γ : ℝ) (Q : Fin 5 → ℝ) (n : Fin 3 → ℝ) : Fin 5 → ℝ :=
  ∑ j : Fin 3, n j • eulerFlux γ Q j

section
variable (γ : ℝ) (Q : Fin 5 → ℝ) (n : Fin 3 → ℝ)
@[simp, grind =] theorem eulerFlux_zero : eulerFlux γ Q 0 =
    ![Q 1, Q 1 * Q 1 / Q 0 + pressure γ Q, Q 1 * Q 2 / Q 0, Q 1 * Q 3 / Q 0,
      (Q 4 + pressure γ Q) * Q 1 / Q 0] := rfl

@[simp, grind =] theorem eulerFlux_one : eulerFlux γ Q 1 =
    ![Q 2, Q 2 * Q 1 / Q 0, Q 2 * Q 2 / Q 0 + pressure γ Q, Q 2 * Q 3 / Q 0,
      (Q 4 + pressure γ Q) * Q 2 / Q 0] := rfl

@[simp, grind =] theorem eulerFlux_two : eulerFlux γ Q 2 =
    ![Q 3, Q 3 * Q 1 / Q 0, Q 3 * Q 2 / Q 0, Q 3 * Q 3 / Q 0 + pressure γ Q,
      (Q 4 + pressure γ Q) * Q 3 / Q 0] := rfl

theorem normalFlux_def : normalFlux γ Q n = ∑ j : Fin 3, n j • eulerFlux γ Q j := rfl
end

section
variable {γ ρ u v w p : ℝ}
/-- Primitive-variable formula for the $x$-directional Euler flux $f_1$. -/
theorem eulerFlux_primToCons_zero (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerFlux γ (primToCons γ ![ρ, u, v, w, p]) 0 =
      ![ρ * u, ρ * u ^ 2 + p, ρ * u * v, ρ * u * w,
        u * (primToCons γ ![ρ, u, v, w, p] 4 + p)] := by
  have hp := pressure_primToCons (V := ![ρ, u, v, w, p]) hγ hρ
  ext i; fin_cases i <;> simp [eulerFlux_zero, hp] <;> field_simp [hρ]

/-- Primitive-variable formula for the $y$-directional Euler flux $f_2$. -/
theorem eulerFlux_primToCons_one (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerFlux γ (primToCons γ ![ρ, u, v, w, p]) 1 =
      ![ρ * v, ρ * v * u, ρ * v ^ 2 + p, ρ * v * w,
        v * (primToCons γ ![ρ, u, v, w, p] 4 + p)] := by
  have hp := pressure_primToCons (V := ![ρ, u, v, w, p]) hγ hρ
  ext i; fin_cases i <;> simp [eulerFlux_one, hp] <;> field_simp [hρ]

/-- Primitive-variable formula for the $z$-directional Euler flux $f_3$. -/
theorem eulerFlux_primToCons_two (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    eulerFlux γ (primToCons γ ![ρ, u, v, w, p]) 2 =
      ![ρ * w, ρ * w * u, ρ * w * v, ρ * w ^ 2 + p,
        w * (primToCons γ ![ρ, u, v, w, p] 4 + p)] := by
  have hp := pressure_primToCons (V := ![ρ, u, v, w, p]) hγ hρ
  ext i; fin_cases i <;> simp [eulerFlux_two, hp] <;> field_simp [hρ]

/-- Primitive-variable formula for the normal Euler flux $F_n(Q)$. -/
theorem normalFlux_primToCons (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (n : Fin 3 → ℝ) :
    normalFlux γ (primToCons γ ![ρ, u, v, w, p]) n =
      let un := u * n 0 + v * n 1 + w * n 2
      ![ρ * un, ρ * un * u + p * n 0, ρ * un * v + p * n 1, ρ * un * w + p * n 2,
        un * (primToCons γ ![ρ, u, v, w, p] 4 + p)] := by
  rw [normalFlux_def, Fin.sum_univ_three, eulerFlux_primToCons_zero hγ hρ,
    eulerFlux_primToCons_one hγ hρ, eulerFlux_primToCons_two hγ hρ]
  ext i; fin_cases i <;> simp <;> ring
end
end StateAndFlux

/-! ### 2. Normal flux Jacobian, Fréchet derivative, and hyperbolic eigenstructure -/

section Hyperbolicity

/-- Exact $5 \times 5$ normal flux Jacobian $A_n(Q) = \partial F_n / \partial Q$ for the 3D
ideal-gas compressible Euler equations in direction $n \in \mathbb{R}^3$. -/
def normalFluxJacobian (γ : ℝ) (Q : Fin 5 → ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  let u := Q 1 / Q 0; let v := Q 2 / Q 0; let w := Q 3 / Q 0
  let un := u * n 0 + v * n 1 + w * n 2; let k := (u ^ 2 + v ^ 2 + w ^ 2) / 2
  let H := totalEnthalpy γ Q; let α := γ - 1
  Matrix.of ![
    ![0, n 0, n 1, n 2, 0],
    ![-u * un + α * k * n 0, un + (1 - α) * u * n 0, u * n 1 - α * v * n 0,
      u * n 2 - α * w * n 0, α * n 0],
    ![-v * un + α * k * n 1, v * n 0 - α * u * n 1, un + (1 - α) * v * n 1,
      v * n 2 - α * w * n 1, α * n 1],
    ![-w * un + α * k * n 2, w * n 0 - α * u * n 2, w * n 1 - α * v * n 2,
      un + (1 - α) * w * n 2, α * n 2],
    ![un * (α * k - H), H * n 0 - α * u * un, H * n 1 - α * v * un,
      H * n 2 - α * w * un, γ * un]
  ]

private abbrev proj5 (i : Fin 5) : (Fin 5 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 5 ↦ ℝ) i

private lemma hasFDerivAt_eq_of_apply {f : (Fin 5 → ℝ) → ℝ} {f' g' : (Fin 5 → ℝ) →L[ℝ] ℝ}
    {Q : Fin 5 → ℝ} (hf : HasFDerivAt f f' Q) (h : ∀ v, f' v = g' v) : HasFDerivAt f g' Q :=
  (ContinuousLinearMap.ext h) ▸ hf

private lemma hasFDerivAt_eq_of_fun {f g : (Fin 5 → ℝ) → ℝ} {f' g' : (Fin 5 → ℝ) →L[ℝ] ℝ}
    {Q : Fin 5 → ℝ} (hf : HasFDerivAt f f' Q) (hfg : ∀ q, f q = g q) (h : ∀ v, f' v = g' v) :
    HasFDerivAt g g' Q := (funext hfg) ▸ hasFDerivAt_eq_of_apply hf h

private lemma hasFDerivAt_div_rho {f : (Fin 5 → ℝ) → ℝ} {f' : (Fin 5 → ℝ) →L[ℝ] ℝ}
    {Q : Fin 5 → ℝ} (hf : HasFDerivAt f f' Q) (hρ : Q 0 ≠ 0) :
    HasFDerivAt (fun q ↦ f q / q 0) ((Q 0)⁻¹ • f' + (-(f Q / (Q 0) ^ 2)) • proj5 0) Q := by
  have hinv := hasFDerivAt_eq_of_apply
    ((hasFDerivAt_inv hρ).comp Q ((proj5 0).hasFDerivAt (x := Q)))
    (fun v ↦ by simp [proj5]; ring) (g' := (-(Q 0 ^ 2)⁻¹) • proj5 0)
  rw [show (fun q ↦ f q / q 0) = (fun q ↦ f q * (q 0)⁻¹) from funext fun _ ↦ div_eq_mul_inv _ _]
  exact hasFDerivAt_eq_of_apply (hf.mul hinv) (fun v ↦ by simp [proj5, smul_eq_mul]; ring)

private lemma hasFDerivAt_pressure (γ : ℝ) {Q : Fin 5 → ℝ} (hρ : Q 0 ≠ 0) :
    HasFDerivAt (pressure γ)
      ((γ - 1) • (proj5 4 - ((2 : ℝ)⁻¹ • ((Q 0)⁻¹ • ((2 * Q 1) • proj5 1 +
        (2 * Q 2) • proj5 2 + (2 * Q 3) • proj5 3) +
        (-(((Q 1) ^ 2 + (Q 2) ^ 2 + (Q 3) ^ 2) / (Q 0) ^ 2)) • proj5 0)))) Q := by
  have hnum : HasFDerivAt (fun q : Fin 5 → ℝ ↦ (q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2)
      ((2 * Q 1) • proj5 1 + (2 * Q 2) • proj5 2 + (2 * Q 3) • proj5 3) Q :=
    hasFDerivAt_eq_of_apply
      ((((proj5 1).hasFDerivAt (x := Q)).pow 2 |>.add
        (((proj5 2).hasFDerivAt (x := Q)).pow 2)).add (((proj5 3).hasFDerivAt (x := Q)).pow 2))
      (fun _ ↦ by simp [proj5])
  rw [show pressure γ = fun q ↦
      (γ - 1) * (q 4 - (2 : ℝ)⁻¹ * (((q 1) ^ 2 + (q 2) ^ 2 + (q 3) ^ 2) / q 0)) from
    funext fun q ↦ by rw [pressure_def, kineticEnergy_def]; ring]
  exact (((proj5 4).hasFDerivAt (x := Q)).sub
    ((hasFDerivAt_div_rho hnum hρ).const_mul (2 : ℝ)⁻¹)).const_mul (γ - 1)

private lemma normalFlux_apply_eq (γ : ℝ) (q : Fin 5 → ℝ) (n : Fin 3 → ℝ) :
    (n 0 * q 1 + n 1 * q 2 + n 2 * q 3 = normalFlux γ q n 0) ∧
    (q 1 * (n 0 * q 1 + n 1 * q 2 + n 2 * q 3) / q 0 + n 0 * pressure γ q = normalFlux γ q n 1) ∧
    (q 2 * (n 0 * q 1 + n 1 * q 2 + n 2 * q 3) / q 0 + n 1 * pressure γ q = normalFlux γ q n 2) ∧
    (q 3 * (n 0 * q 1 + n 1 * q 2 + n 2 * q 3) / q 0 + n 2 * pressure γ q = normalFlux γ q n 3) ∧
    ((q 4 + pressure γ q) * (n 0 * q 1 + n 1 * q 2 + n 2 * q 3) / q 0 = normalFlux γ q n 4) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [normalFlux_def, Fin.sum_univ_three] <;> ring

private lemma hasFDerivAt_normalFlux_comp (γ : ℝ) {Q : Fin 5 → ℝ} (hρ : Q 0 ≠ 0)
    (n : Fin 3 → ℝ) (i : Fin 5) :
    HasFDerivAt (fun q ↦ normalFlux γ q n i)
      ((proj5 i).comp (Matrix.toLin' (normalFluxJacobian γ Q n)).toContinuousLinearMap) Q :=
  let h1 := (proj5 1).hasFDerivAt (x := Q); let h2 := (proj5 2).hasFDerivAt (x := Q)
  let h3 := (proj5 3).hasFDerivAt (x := Q); let h4 := (proj5 4).hasFDerivAt (x := Q)
  let hp := hasFDerivAt_pressure γ hρ
  let hMn : HasFDerivAt (fun q : Fin 5 → ℝ ↦ n 0 * q 1 + n 1 * q 2 + n 2 * q 3)
      (n 0 • proj5 1 + n 1 • proj5 2 + n 2 • proj5 3) Q :=
    ((h1.const_mul (n 0)).add (h2.const_mul (n 1))).add (h3.const_mul (n 2))
  match i with
  | 0 => hasFDerivAt_eq_of_fun hMn (fun q ↦ (normalFlux_apply_eq γ q n).1) fun _ ↦ by
      simp [proj5, normalFluxJacobian, dotProduct, Fin.sum_univ_five]
  | 1 => hasFDerivAt_eq_of_fun ((hasFDerivAt_div_rho (h1.mul hMn) hρ).add (hp.const_mul _))
      (fun q ↦ (normalFlux_apply_eq γ q n).2.1) fun _ ↦ by
      simp [proj5, normalFluxJacobian, dotProduct, Fin.sum_univ_five]; field_simp [hρ]; ring
  | 2 => hasFDerivAt_eq_of_fun ((hasFDerivAt_div_rho (h2.mul hMn) hρ).add (hp.const_mul _))
      (fun q ↦ (normalFlux_apply_eq γ q n).2.2.1) fun _ ↦ by
      simp [proj5, normalFluxJacobian, dotProduct, Fin.sum_univ_five]; field_simp [hρ]; ring
  | 3 => hasFDerivAt_eq_of_fun ((hasFDerivAt_div_rho (h3.mul hMn) hρ).add (hp.const_mul _))
      (fun q ↦ (normalFlux_apply_eq γ q n).2.2.2.1) fun _ ↦ by
      simp [proj5, normalFluxJacobian, dotProduct, Fin.sum_univ_five]; field_simp [hρ]; ring
  | 4 => hasFDerivAt_eq_of_fun (hasFDerivAt_div_rho ((h4.add hp).mul hMn) hρ)
      (fun q ↦ (normalFlux_apply_eq γ q n).2.2.2.2) fun _ ↦ by
      simp [proj5, normalFluxJacobian, dotProduct, Fin.sum_univ_five,
        totalEnthalpy_def, pressure_def, kineticEnergy_def]; field_simp [hρ]; ring

/-- The explicit $5 \times 5$ matrix `normalFluxJacobian γ Q n` is the exact Fréchet derivative of
the normal Euler flux $q \mapsto F_n(q)$ at every conservative state $Q$ with $Q_0 \neq 0$. -/
theorem hasFDerivAt_normalFlux (γ : ℝ) {Q : Fin 5 → ℝ} (hρ : Q 0 ≠ 0) (n : Fin 3 → ℝ) :
    HasFDerivAt (fun q ↦ normalFlux γ q n)
      (Matrix.toLin' (normalFluxJacobian γ Q n)).toContinuousLinearMap Q := by
  have hpi := hasFDerivAt_pi.mpr (hasFDerivAt_normalFlux_comp γ hρ n)
  have heq : ContinuousLinearMap.pi (fun i : Fin 5 ↦
      (proj5 i).comp (Matrix.toLin' (normalFluxJacobian γ Q n)).toContinuousLinearMap) =
      (Matrix.toLin' (normalFluxJacobian γ Q n)).toContinuousLinearMap := by ext v i; rfl
  rw [← heq]; exact hpi

/-- Characteristic wave speeds $(u_n - c, u_n, u_n, u_n, u_n + c)$ of `normalFluxJacobian`. -/
def eulerEigenvalues (γ : ℝ) (Q : Fin 5 → ℝ) (n : Fin 3 → ℝ) : Fin 5 → ℝ :=
  let un := velocity Q ⬝ᵥ n; let c := soundSpeed γ Q
  ![un - c, un, un, un, un + c]
section
variable (γ : ℝ) (Q : Fin 5 → ℝ) (n : Fin 3 → ℝ)
@[simp, grind =] theorem eulerEigenvalues_zero :
    eulerEigenvalues γ Q n 0 = velocity Q ⬝ᵥ n - soundSpeed γ Q := rfl

@[simp, grind =] theorem eulerEigenvalues_one : eulerEigenvalues γ Q n 1 = velocity Q ⬝ᵥ n := rfl

@[simp, grind =] theorem eulerEigenvalues_two : eulerEigenvalues γ Q n 2 = velocity Q ⬝ᵥ n := rfl

@[simp, grind =] theorem eulerEigenvalues_three : eulerEigenvalues γ Q n 3 = velocity Q ⬝ᵥ n := rfl

@[simp, grind =] theorem eulerEigenvalues_four :
    eulerEigenvalues γ Q n 4 = velocity Q ⬝ᵥ n + soundSpeed γ Q := rfl
end

/-- The five explicit right eigenvectors of `normalFluxJacobian γ Q n` for normal $n$ and
tangential vectors $t_1, t_2 \in \mathbb{R}^3$: acoustic ($r_0, r_4$), entropy ($r_1$), and shear
($r_2, r_3$) modes. -/
def eulerRightEigenvectors (γ : ℝ) (Q : Fin 5 → ℝ) (n t₁ t₂ : Fin 3 → ℝ) :
    Fin 5 → Fin 5 → ℝ :=
  let u := Q 1 / Q 0; let v := Q 2 / Q 0; let w := Q 3 / Q 0
  let un := velocity Q ⬝ᵥ n; let c := soundSpeed γ Q
  let k := (u ^ 2 + v ^ 2 + w ^ 2) / 2; let H := totalEnthalpy γ Q
  ![![1, u - c * n 0, v - c * n 1, w - c * n 2, H - c * un],
    ![1, u, v, w, k],
    ![0, t₁ 0, t₁ 1, t₁ 2, velocity Q ⬝ᵥ t₁],
    ![0, t₂ 0, t₂ 1, t₂ 2, velocity Q ⬝ᵥ t₂],
    ![1, u + c * n 0, v + c * n 1, w + c * n 2, H + c * un]]

private lemma vec5_eq_smul {a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 c : ℝ}
    (h0 : a0 = c * b0) (h1 : a1 = c * b1) (h2 : a2 = c * b2) (h3 : a3 = c * b3)
    (h4 : a4 = c * b4) : ![a0, a1, a2, a3, a4] = c • ![b0, b1, b2, b3, b4] := by
  ext i; fin_cases i <;> simp [h0, h1, h2, h3, h4]

private lemma normalFluxJacobian_mulVec_eq (γ : ℝ) (Q : Fin 5 → ℝ) (n : Fin 3 → ℝ)
    (r0 r1 r2 r3 r4 : ℝ) :
    let u := Q 1 / Q 0; let v := Q 2 / Q 0; let w := Q 3 / Q 0
    let un := u * n 0 + v * n 1 + w * n 2; let k := (u ^ 2 + v ^ 2 + w ^ 2) / 2
    let H := totalEnthalpy γ Q; let rn := r1 * n 0 + r2 * n 1 + r3 * n 2
    let dp := (γ - 1) * (k * r0 - (u * r1 + v * r2 + w * r3) + r4)
    normalFluxJacobian γ Q n *ᵥ ![r0, r1, r2, r3, r4] =
      ![rn, -u * un * r0 + un * r1 + u * rn + n 0 * dp,
        -v * un * r0 + un * r2 + v * rn + n 1 * dp,
        -w * un * r0 + un * r3 + w * rn + n 2 * dp,
        -H * un * r0 + H * rn + un * r4 + un * dp] := by
  ext i; fin_cases i <;>
    simp [normalFluxJacobian, Matrix.mulVec, dotProduct, Fin.sum_univ_five] <;> ring

private lemma velocity_dot (Q : Fin 5 → ℝ) (v : Fin 3 → ℝ) :
    velocity Q ⬝ᵥ v = Q 1 / Q 0 * v 0 + Q 2 / Q 0 * v 1 + Q 3 / Q 0 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma normalFluxJacobian_mulVec_acoustic {γ : ℝ} {Q : Fin 5 → ℝ} {n : Fin 3 → ℝ}
    (hQ : IsPhysical γ Q) (hn : n ⬝ᵥ n = 1) {s : ℝ} (hs : s ^ 2 = (soundSpeed γ Q) ^ 2) :
    let u := Q 1 / Q 0; let v := Q 2 / Q 0; let w := Q 3 / Q 0
    let un := velocity Q ⬝ᵥ n; let H := totalEnthalpy γ Q
    normalFluxJacobian γ Q n *ᵥ ![1, u + s * n 0, v + s * n 1, w + s * n 2, H + s * un] =
      (un + s) • ![1, u + s * n 0, v + s * n 1, w + s * n 2, H + s * un] := by
  have hH : (γ - 1) * (totalEnthalpy γ Q -
      ((Q 1 / Q 0) ^ 2 + (Q 2 / Q 0) ^ 2 + (Q 3 / Q 0) ^ 2) / 2) = s ^ 2 := by
    have h := totalEnthalpy_eq hQ; rw [← hs] at h
    simp only [dotProduct, Fin.sum_univ_three, velocity_zero, velocity_one, velocity_two] at h
    have hγ1 : γ - 1 ≠ 0 := ne_of_gt hQ.gamma_sub_one_pos
    field_simp [hγ1] at h ⊢; linear_combination h
  have hn' : n 0 * n 0 + n 1 * n 1 + n 2 * n 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three] using hn
  dsimp only; rw [normalFluxJacobian_mulVec_eq, velocity_dot]
  exact vec5_eq_smul (by linear_combination s * hn')
    (by linear_combination (Q 1 / Q 0) * s * hn' + n 0 * hH)
    (by linear_combination (Q 2 / Q 0) * s * hn' + n 1 * hH)
    (by linear_combination (Q 3 / Q 0) * s * hn' + n 2 * hH)
    (by linear_combination totalEnthalpy γ Q * s * hn' +
      (Q 1 / Q 0 * n 0 + Q 2 / Q 0 * n 1 + Q 3 / Q 0 * n 2) * hH)

private lemma normalFluxJacobian_mulVec_shear (γ : ℝ) (Q : Fin 5 → ℝ) {n t : Fin 3 → ℝ}
    (ht : t ⬝ᵥ n = 0) :
    normalFluxJacobian γ Q n *ᵥ ![0, t 0, t 1, t 2, velocity Q ⬝ᵥ t] =
      (velocity Q ⬝ᵥ n) • ![0, t 0, t 1, t 2, velocity Q ⬝ᵥ t] := by
  have ht' : t 0 * n 0 + t 1 * n 1 + t 2 * n 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using ht
  rw [normalFluxJacobian_mulVec_eq, velocity_dot, velocity_dot]
  exact vec5_eq_smul (by linear_combination ht') (by linear_combination (Q 1 / Q 0) * ht')
    (by linear_combination (Q 2 / Q 0) * ht') (by linear_combination (Q 3 / Q 0) * ht')
    (by linear_combination totalEnthalpy γ Q * ht')

/-- Exact right-eigenvector equation $A_n(Q) r_k = \lambda_k r_k$ for all five characteristic modes
whenever $Q$ is physically admissible, $n$ is a unit vector, and $t_1, t_2 \perp n$. -/
theorem normalFluxJacobian_mulVec_eulerRightEigenvectors {γ : ℝ} {Q : Fin 5 → ℝ}
    {n t₁ t₂ : Fin 3 → ℝ} (hQ : IsPhysical γ Q) (hn : n ⬝ᵥ n = 1)
    (ht₁ : t₁ ⬝ᵥ n = 0) (ht₂ : t₂ ⬝ᵥ n = 0) (k : Fin 5) :
    normalFluxJacobian γ Q n *ᵥ eulerRightEigenvectors γ Q n t₁ t₂ k =
      eulerEigenvalues γ Q n k • eulerRightEigenvectors γ Q n t₁ t₂ k := by
  match k with
  | 0 => simpa [eulerRightEigenvectors, sub_eq_add_neg, neg_mul] using
      normalFluxJacobian_mulVec_acoustic hQ hn (s := -soundSpeed γ Q) (by ring)
  | 1 =>
    dsimp only [eulerRightEigenvectors, eulerEigenvalues, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [normalFluxJacobian_mulVec_eq, velocity_dot]
    exact vec5_eq_smul (by ring) (by ring) (by ring) (by ring) (by ring)
  | 2 => exact normalFluxJacobian_mulVec_shear γ Q ht₁
  | 3 => exact normalFluxJacobian_mulVec_shear γ Q ht₂
  | 4 => exact normalFluxJacobian_mulVec_acoustic hQ hn (s := soundSpeed γ Q) rfl

/-- Linear independence of the five right eigenvectors on every physically admissible state and
every orthonormal frame $(n, t_1, t_2)$ in $\mathbb{R}^3$. -/
theorem linearIndependent_eulerRightEigenvectors {γ : ℝ} {Q : Fin 5 → ℝ}
    {n t₁ t₂ : Fin 3 → ℝ} (hQ : IsPhysical γ Q)
    (hn : n ⬝ᵥ n = 1) (ht₁n : t₁ ⬝ᵥ n = 0) (ht₂n : t₂ ⬝ᵥ n = 0)
    (ht₁ : t₁ ⬝ᵥ t₁ = 1) (ht₂ : t₂ ⬝ᵥ t₂ = 1) (ht₁₂ : t₁ ⬝ᵥ t₂ = 0) :
    LinearIndependent ℝ (eulerRightEigenvectors γ Q n t₁ t₂) := by
  rw [Fintype.linearIndependent_iff]; intro a ha
  set u := Q 1 / Q 0; set v := Q 2 / Q 0; set w := Q 3 / Q 0; set c := soundSpeed γ Q
  have hc : 0 < c := soundSpeed_pos hQ
  have hHsub : totalEnthalpy γ Q - (u ^ 2 + v ^ 2 + w ^ 2) / 2 = c ^ 2 / (γ - 1) := by
    have hH := totalEnthalpy_eq hQ
    simp only [dotProduct, Fin.sum_univ_three, velocity_zero, velocity_one, velocity_two] at hH
    nlinarith [sq u, sq v, sq w]
  have hcomp : ∀ i : Fin 5, ∑ k : Fin 5, a k * eulerRightEigenvectors γ Q n t₁ t₂ k i = 0 :=
    fun i ↦ by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congr_fun ha i
  have h0 : a 0 + a 1 + a 4 = 0 := by
    simpa [Fin.sum_univ_five, eulerRightEigenvectors] using hcomp 0
  have hv0 : (a 4 - a 0) * c * n 0 + a 2 * t₁ 0 + a 3 * t₂ 0 = 0 := by
    have h := hcomp 1; simp [Fin.sum_univ_five, eulerRightEigenvectors] at h
    linear_combination h - u * h0
  have hv1 : (a 4 - a 0) * c * n 1 + a 2 * t₁ 1 + a 3 * t₂ 1 = 0 := by
    have h := hcomp 2; simp [Fin.sum_univ_five, eulerRightEigenvectors] at h
    linear_combination h - v * h0
  have hv2 : (a 4 - a 0) * c * n 2 + a 2 * t₁ 2 + a 3 * t₂ 2 = 0 := by
    have h := hcomp 3; simp [Fin.sum_univ_five, eulerRightEigenvectors] at h
    linear_combination h - w * h0
  simp only [dotProduct, Fin.sum_univ_three] at hn ht₁n ht₂n ht₁ ht₂ ht₁₂
  have ha40 : a 4 = a 0 := sub_eq_zero.mp ((mul_eq_zero.mp (by
    linear_combination n 0 * hv0 + n 1 * hv1 + n 2 * hv2 - (a 4 - a 0) * c * hn -
      a 2 * ht₁n - a 3 * ht₂n : (a 4 - a 0) * c = 0)).resolve_right (ne_of_gt hc))
  have ha2 : a 2 = 0 := by linear_combination t₁ 0 * hv0 + t₁ 1 * hv1 + t₁ 2 * hv2 -
    (a 4 - a 0) * c * ht₁n - a 2 * ht₁ - a 3 * ht₁₂
  have ha3 : a 3 = 0 := by linear_combination t₂ 0 * hv0 + t₂ 1 * hv1 + t₂ 2 * hv2 -
    (a 4 - a 0) * c * ht₂n - a 2 * ht₁₂ - a 3 * ht₂
  have ha1 : a 1 = -(2 * a 0) := by linarith
  have h4' : 2 * a 0 * (c ^ 2 / (γ - 1)) = 0 := by
    have h4 := hcomp 4
    simp [Fin.sum_univ_five, eulerRightEigenvectors, ha40, ha2, ha3, ha1] at h4
    rw [← hHsub]; linarith
  have ha0 : a 0 = 0 := by
    have hpos : 0 < c ^ 2 / (γ - 1) := div_pos (sq_pos_of_pos hc) hQ.gamma_sub_one_pos
    linarith [(mul_eq_zero.mp h4').resolve_right (ne_of_gt hpos)]
  intro k; fin_cases k <;> simp [ha0, ha1, ha2, ha3, ha40]

private lemma ortho_completion_aux {a b c : ℝ} (hn : a ^ 2 + b ^ 2 + c ^ 2 = 1)
    (hbc : 0 < b ^ 2 + c ^ 2) :
    let s := Real.sqrt (b ^ 2 + c ^ 2)
    (0 * a + (-c / s) * b + (b / s) * c = 0) ∧
    (s * a + (-(a * b) / s) * b + (-(a * c) / s) * c = 0) ∧
    (0 * 0 + (-c / s) * (-c / s) + (b / s) * (b / s) = 1) ∧
    (s * s + (-(a * b) / s) * (-(a * b) / s) + (-(a * c) / s) * (-(a * c) / s) = 1) ∧
    (0 * s + (-c / s) * (-(a * b) / s) + (b / s) * (-(a * c) / s) = 0) := by
  set s := Real.sqrt (b ^ 2 + c ^ 2)
  have hs_sq : s ^ 2 = b ^ 2 + c ^ 2 := Real.sq_sqrt (le_of_lt hbc)
  have hs_ne : s ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hbc)
  refine ⟨by field_simp [hs_ne]; ring,
    by field_simp [hs_ne]; linear_combination a * hs_sq,
    by field_simp [hs_ne]; linear_combination -hs_sq,
    by field_simp [hs_ne]; linear_combination (s ^ 2 - a ^ 2) * hs_sq + s ^ 2 * hn,
    by field_simp [hs_ne]; ring⟩

/-- Every unit vector $n \in \mathbb{R}^3$ extends to an orthonormal frame $(n, t_1, t_2)$. -/
theorem exists_orthonormal_tangent_completion {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) :
    ∃ t₁ t₂ : Fin 3 → ℝ,
      t₁ ⬝ᵥ n = 0 ∧ t₂ ⬝ᵥ n = 0 ∧ t₁ ⬝ᵥ t₁ = 1 ∧ t₂ ⬝ᵥ t₂ = 1 ∧ t₁ ⬝ᵥ t₂ = 0 := by
  have hn' : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hn
  by_cases h0 : n 0 ^ 2 ≤ 1 / 2
  · set s := Real.sqrt (n 1 ^ 2 + n 2 ^ 2)
    have h := ortho_completion_aux hn' (by nlinarith)
    refine ⟨![0, -n 2 / s, n 1 / s], ![s, -n 0 * n 1 / s, -n 0 * n 2 / s], ?_⟩
    simpa [dotProduct, Fin.sum_univ_three] using h
  · set s := Real.sqrt (n 0 ^ 2 + n 2 ^ 2)
    rcases ortho_completion_aux (a := n 1) (b := n 0) (c := n 2) (by linarith)
      (by nlinarith [sq_nonneg (n 2)]) with ⟨h1, h2, h3, h4, h5⟩
    refine ⟨![-n 2 / s, 0, n 0 / s], ![-n 1 * n 0 / s, s, -n 1 * n 2 / s],
      ?_, ?_, ?_, ?_, ?_⟩ <;> (simp [dotProduct, Fin.sum_univ_three]; linarith)

/-- **Hyperbolicity of the 3D compressible Euler equations**: for every physically admissible
state $Q$ and every unit spatial normal $n \in \mathbb{R}^3$, `normalFluxJacobian γ Q n` admits
a linearly independent eigenbasis in $\mathbb{R}^5$ with real eigenvalues
$(u_n - c, u_n, u_n, u_n, u_n + c)$. -/
theorem exists_hyperbolic_eigenbasis {γ : ℝ} {Q : Fin 5 → ℝ} {n : Fin 3 → ℝ}
    (hQ : IsPhysical γ Q) (hn : n ⬝ᵥ n = 1) :
    ∃ R : Fin 5 → Fin 5 → ℝ,
      LinearIndependent ℝ R ∧
      ∀ k : Fin 5, normalFluxJacobian γ Q n *ᵥ R k = eulerEigenvalues γ Q n k • R k := by
  rcases exists_orthonormal_tangent_completion hn with ⟨t₁, t₂, ht₁n, ht₂n, ht₁, ht₂, ht₁₂⟩
  exact ⟨eulerRightEigenvectors γ Q n t₁ t₂,
    linearIndependent_eulerRightEigenvectors hQ hn ht₁n ht₂n ht₁ ht₂ ht₁₂,
    normalFluxJacobian_mulVec_eulerRightEigenvectors hQ hn ht₁n ht₂n⟩

/-- Exact ALE wave-speed spectral radius identity: for any $a \in \mathbb{R}$ and $c, r \ge 0$,
$\max(|a - c r|, |a|, |a + c r|) = |a| + c r$. -/
theorem aleWaveSpeed_max_eq (a c r : ℝ) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    max (max |a - c * r| |a|) |a + c * r| = |a| + c * r := by
  have hs : 0 ≤ c * r := mul_nonneg hc hr
  apply le_antisymm
  · refine max_le (max_le ?_ (by linarith)) ?_
    · simpa [sub_eq_add_neg, abs_neg, abs_of_nonneg hs] using abs_add_le a (-(c * r))
    · simpa [abs_of_nonneg hs] using abs_add_le a (c * r)
  · by_cases ha : 0 ≤ a
    · have h : |a| + c * r = |a + c * r| := by
        rw [abs_of_nonneg ha, abs_of_nonneg (add_nonneg ha hs)]
      rw [h]; exact le_max_right _ _
    · push Not at ha
      have h : |a| + c * r = |a - c * r| := by
        rw [abs_of_neg ha, abs_of_neg (by linarith : a - c * r < 0)]; ring
      rw [h]; exact le_trans (le_max_left _ _) (le_max_left _ _)

end Hyperbolicity

/-! ### 3. General multidimensional ALE Rusanov numerical flux -/

section AleRusanov

/-- Space-time physical flux $n_t Q + \sum_{j=0}^{2} n_j F_j(Q)$ for a $\nu$-component 3D
conservation law with flux $F$ and 4D space-time normal $n = (n_x, n_y, n_z, n_t)$. -/
def spaceTimeFlux {ν : ℕ} (F : (Fin ν → ℝ) → Fin 3 → Fin ν → ℝ)
    (Q : Fin ν → ℝ) (n : Fin 4 → ℝ) : Fin ν → ℝ :=
  n 3 • Q + ∑ j : Fin 3, n j.castSucc • F Q j

/-- General multidimensional ALE Rusanov numerical flux with wave-speed bound `sMax`. -/
def aleRusanovFlux {ν : ℕ} (F : (Fin ν → ℝ) → Fin 3 → Fin ν → ℝ)
    (sMax : (Fin ν → ℝ) → (Fin ν → ℝ) → (Fin 4 → ℝ) → ℝ)
    (qL qR : Fin ν → ℝ) (n : Fin 4 → ℝ) : Fin ν → ℝ :=
  (1 / 2 : ℝ) • (spaceTimeFlux F qL n + spaceTimeFlux F qR n) -
    (1 / 2 : ℝ) • sMax qL qR n • (qR - qL)

section
variable {ν : ℕ} (F : (Fin ν → ℝ) → Fin 3 → Fin ν → ℝ)
  (sMax : (Fin ν → ℝ) → (Fin ν → ℝ) → (Fin 4 → ℝ) → ℝ)
theorem spaceTimeFlux_def (Q : Fin ν → ℝ) (n : Fin 4 → ℝ) :
    spaceTimeFlux F Q n = n 3 • Q + ∑ j : Fin 3, n j.castSucc • F Q j := rfl

theorem aleRusanovFlux_def (qL qR : Fin ν → ℝ) (n : Fin 4 → ℝ) :
    aleRusanovFlux F sMax qL qR n = (1 / 2 : ℝ) • (spaceTimeFlux F qL n + spaceTimeFlux F qR n) -
      (1 / 2 : ℝ) • sMax qL qR n • (qR - qL) := rfl

@[simp, grind =] theorem spaceTimeFlux_neg (Q : Fin ν → ℝ) (n : Fin 4 → ℝ) :
    spaceTimeFlux F Q (-n) = -spaceTimeFlux F Q n := by
  ext i; simp [spaceTimeFlux_def, Fin.sum_univ_three]; ring

/-- Consistency of the general ALE Rusanov numerical flux on identical states $q_L = q_R = q$. -/
@[simp, grind =] theorem aleRusanovFlux_self (q : Fin ν → ℝ) (n : Fin 4 → ℝ) :
    aleRusanovFlux F sMax q q n = spaceTimeFlux F q n := by
  ext i; simp [aleRusanovFlux_def]; ring

/-- Conservativity of the general ALE Rusanov flux whenever `sMax` is swap-and-negation
invariant. -/
theorem aleRusanovFlux_antisymm {qL qR : Fin ν → ℝ} {n : Fin 4 → ℝ}
    (hs : sMax qL qR n = sMax qR qL (-n)) :
    aleRusanovFlux F sMax qL qR n + aleRusanovFlux F sMax qR qL (-n) = 0 := by
  ext i; simp [aleRusanovFlux_def, spaceTimeFlux_neg, hs]; ring
end

/-- Single-state ALE maximum characteristic speed
$|\mathbf{u} \cdot \mathbf{n}_x + n_t| + c \|\mathbf{n}_x\|_2$ for 3D compressible Euler. -/
def eulerAleWaveSpeed (γ : ℝ) (Q : Fin 5 → ℝ) (n : Fin 4 → ℝ) : ℝ :=
  |velocity Q ⬝ᵥ Fin.init n + n 3| + soundSpeed γ Q * Real.sqrt (Fin.init n ⬝ᵥ Fin.init n)

/-- Two-state ALE Rusanov maximum wave speed for the 3D compressible Euler equations. -/
def eulerAleMaxSpeed (γ : ℝ) (qL qR : Fin 5 → ℝ) (n : Fin 4 → ℝ) : ℝ :=
  max (eulerAleWaveSpeed γ qL n) (eulerAleWaveSpeed γ qR n)

section
variable (γ : ℝ) (Q qL qR q : Fin 5 → ℝ) (n : Fin 4 → ℝ)
theorem eulerAleWaveSpeed_def : eulerAleWaveSpeed γ Q n =
    |velocity Q ⬝ᵥ Fin.init n + n 3| + soundSpeed γ Q * Real.sqrt (Fin.init n ⬝ᵥ Fin.init n) := rfl

theorem eulerAleMaxSpeed_def :
    eulerAleMaxSpeed γ qL qR n = max (eulerAleWaveSpeed γ qL n) (eulerAleWaveSpeed γ qR n) := rfl

theorem eulerAleWaveSpeed_nonneg : 0 ≤ eulerAleWaveSpeed γ Q n :=
  add_nonneg (abs_nonneg _) (mul_nonneg (soundSpeed_nonneg γ Q) (Real.sqrt_nonneg _))

@[simp, grind =] theorem eulerAleWaveSpeed_neg :
    eulerAleWaveSpeed γ Q (-n) = eulerAleWaveSpeed γ Q n := by
  have hinit : Fin.init (-n) = -Fin.init n := by ext j; simp [Fin.init]
  rw [eulerAleWaveSpeed_def, eulerAleWaveSpeed_def, hinit, dotProduct_neg, Pi.neg_apply,
    neg_dotProduct, dotProduct_neg, neg_neg, ← neg_add, abs_neg]

/-- The single-state Euler ALE wave speed equals the space-time characteristic spectral radius. -/
theorem eulerAleWaveSpeed_eq_max_eigenvalues :
    let a := velocity Q ⬝ᵥ Fin.init n + n 3
    let cr := soundSpeed γ Q * Real.sqrt (Fin.init n ⬝ᵥ Fin.init n)
    max (max |a - cr| |a|) |a + cr| = eulerAleWaveSpeed γ Q n :=
  aleWaveSpeed_max_eq _ _ _ (soundSpeed_nonneg γ Q) (Real.sqrt_nonneg _)

/-- Nonnegativity of the Euler ALE Rusanov maximum wave speed. -/
theorem eulerAleMaxSpeed_nonneg : 0 ≤ eulerAleMaxSpeed γ qL qR n :=
  le_trans (eulerAleWaveSpeed_nonneg γ qL n) (le_max_left _ _)

/-- Invariance of `eulerAleMaxSpeed` under simultaneous state swap and normal reversal. -/
theorem eulerAleMaxSpeed_swap_neg :
    eulerAleMaxSpeed γ qL qR n = eulerAleMaxSpeed γ qR qL (-n) := by
  rw [eulerAleMaxSpeed_def, eulerAleMaxSpeed_def, eulerAleWaveSpeed_neg, eulerAleWaveSpeed_neg,
    max_comm]

/-- Unconditional consistency of the 3D compressible Euler ALE Rusanov numerical flux. -/
theorem eulerAleRusanov_self :
    aleRusanovFlux (eulerFlux γ) (eulerAleMaxSpeed γ) q q n =
      spaceTimeFlux (eulerFlux γ) q n := aleRusanovFlux_self _ _ q n

/-- Unconditional conservativity of the 3D compressible Euler ALE Rusanov numerical flux. -/
theorem eulerAleRusanov_antisymm :
    aleRusanovFlux (eulerFlux γ) (eulerAleMaxSpeed γ) qL qR n +
      aleRusanovFlux (eulerFlux γ) (eulerAleMaxSpeed γ) qR qL (-n) = 0 :=
  aleRusanovFlux_antisymm _ _ (eulerAleMaxSpeed_swap_neg γ qL qR n)
end
end AleRusanov

/-! ### 4. Classical solutions, stationary profiles, and 3D Shu-type isentropic vortex -/

section ClassicalSolutions

/-- A conservative state field $Q : \mathbb{R}^3 \times \mathbb{R} \to \mathbb{R}^5$ is a
classical solution of the 3D ideal-gas compressible Euler equations on $U \subseteq
\mathbb{R}^3 \times \mathbb{R}$ if at every $(x, t) \in U$ it is physically admissible,
differentiable in time and each spatial flux direction, and satisfies
$\partial_t Q + \sum_{j=0}^{2} \partial_{x_j} f_j(Q) = 0$. -/
def IsClassicalEulerSolution (γ : ℝ) (Q : (Fin 3 → ℝ) → ℝ → (Fin 5 → ℝ))
    (U : Set ((Fin 3 → ℝ) × ℝ)) : Prop :=
  ∀ x t, (x, t) ∈ U →
    IsPhysical γ (Q x t) ∧ DifferentiableAt ℝ (fun s ↦ Q x s) t ∧
      (∀ j : Fin 3,
        DifferentiableAt ℝ (fun s ↦ eulerFlux γ (Q (Function.update x j s) t) j) (x j)) ∧
      deriv (fun s ↦ Q x s) t +
        ∑ j : Fin 3, deriv (fun s ↦ eulerFlux γ (Q (Function.update x j s) t) j) (x j) = 0

section
variable {γ : ℝ} {Q : (Fin 3 → ℝ) → ℝ → (Fin 5 → ℝ)} {U V : Set ((Fin 3 → ℝ) × ℝ)}
@[grind =] theorem isClassicalEulerSolution_iff :
    IsClassicalEulerSolution γ Q U ↔ ∀ x t, (x, t) ∈ U →
      IsPhysical γ (Q x t) ∧ DifferentiableAt ℝ (fun s ↦ Q x s) t ∧
        (∀ j : Fin 3,
          DifferentiableAt ℝ (fun s ↦ eulerFlux γ (Q (Function.update x j s) t) j) (x j)) ∧
        deriv (fun s ↦ Q x s) t +
          ∑ j : Fin 3, deriv (fun s ↦ eulerFlux γ (Q (Function.update x j s) t) j) (x j) = 0 :=
  Iff.rfl

/-- Constructor for `IsClassicalEulerSolution` from explicit `HasDerivAt` witnesses. -/
theorem isClassicalEulerSolution_of_hasDerivAt
    (h : ∀ x t, (x, t) ∈ U → IsPhysical γ (Q x t) ∧
      ∃ (dQt : Fin 5 → ℝ) (dF : Fin 3 → Fin 5 → ℝ), HasDerivAt (fun s ↦ Q x s) dQt t ∧
        (∀ j : Fin 3,
          HasDerivAt (fun s ↦ eulerFlux γ (Q (Function.update x j s) t) j) (dF j) (x j)) ∧
        dQt + ∑ j : Fin 3, dF j = 0) :
    IsClassicalEulerSolution γ Q U := by
  intro x t hxt; rcases h x t hxt with ⟨hphys, dQt, dF, hdt, hdF, hsum⟩
  refine ⟨hphys, hdt.differentiableAt, fun j ↦ (hdF j).differentiableAt, ?_⟩
  rw [hdt.deriv]; simpa [fun j ↦ (hdF j).deriv] using hsum

/-- Restriction monotonicity of `IsClassicalEulerSolution` to subsets. -/
theorem IsClassicalEulerSolution.mono (hQ : IsClassicalEulerSolution γ Q U) (hVU : V ⊆ U) :
    IsClassicalEulerSolution γ Q V := fun x t hxt ↦ hQ x t (hVU hxt)
end

/-- Stationary pressure-balanced density profile $(\rho(x), 0, 0, 0, p_0)$ in conservative form. -/
def stationaryDensityState (γ : ℝ) (ρ : (Fin 3 → ℝ) → ℝ) (p₀ : ℝ)
    (x : Fin 3 → ℝ) (_t : ℝ) : Fin 5 → ℝ := primToCons γ ![ρ x, 0, 0, 0, p₀]

theorem stationaryDensityState_def (γ : ℝ) (ρ : (Fin 3 → ℝ) → ℝ) (p₀ : ℝ)
    (x : Fin 3 → ℝ) (t : ℝ) :
    stationaryDensityState γ ρ p₀ x t = primToCons γ ![ρ x, 0, 0, 0, p₀] := rfl

/-- Physical admissibility of any positive stationary pressure-balanced density profile. -/
theorem stationaryDensityState_isPhysical {γ p₀ : ℝ} {ρ : (Fin 3 → ℝ) → ℝ}
    (hγ : 1 < γ) (hp₀ : 0 < p₀) (hρ : ∀ x, 0 < ρ x) (x : Fin 3 → ℝ) (t : ℝ) :
    IsPhysical γ (stationaryDensityState γ ρ p₀ x t) :=
  isPhysical_primToCons_iff.mpr ⟨hγ, hρ x, hp₀⟩

/-- **Stationary pressure-balanced density solutions**: for any $\gamma > 1$, constant pressure
$p_0 > 0$, and arbitrary positive density profile $\rho : \mathbb{R}^3 \to (0, \infty)$ (requiring
no spatial regularity on $\rho$), `stationaryDensityState γ ρ p₀` is an exact classical Euler
solution on $\mathbb{R}^3 \times \mathbb{R}$. -/
theorem stationaryDensityState_isClassicalEulerSolution {γ p₀ : ℝ} {ρ : (Fin 3 → ℝ) → ℝ}
    (hγ : 1 < γ) (hp₀ : 0 < p₀) (hρ : ∀ x, 0 < ρ x) :
    IsClassicalEulerSolution γ (stationaryDensityState γ ρ p₀) Set.univ := by
  apply isClassicalEulerSolution_of_hasDerivAt; intro x t _
  have hconst (j : Fin 3) (c : Fin 5 → ℝ)
      (hc : ∀ s, eulerFlux γ (stationaryDensityState γ ρ p₀ (Function.update x j s) t) j = c) :
      HasDerivAt (fun s ↦ eulerFlux γ (stationaryDensityState γ ρ p₀ (Function.update x j s) t) j)
        0 (x j) := by rw [show _ = fun _ ↦ c from funext hc]; exact hasDerivAt_const _ _
  have hγ' := ne_of_gt hγ
  refine ⟨stationaryDensityState_isPhysical hγ hp₀ hρ x t, 0, fun _ ↦ 0,
    hasDerivAt_const t _, fun j ↦ match j with
    | 0 => hconst 0 ![0, p₀, 0, 0, 0] fun _ ↦ by
        rw [stationaryDensityState_def, eulerFlux_primToCons_zero hγ' (ne_of_gt (hρ _))]
        ext i; fin_cases i <;> simp
    | 1 => hconst 1 ![0, 0, p₀, 0, 0] fun _ ↦ by
        rw [stationaryDensityState_def, eulerFlux_primToCons_one hγ' (ne_of_gt (hρ _))]
        ext i; fin_cases i <;> simp
    | 2 => hconst 2 ![0, 0, 0, p₀, 0] fun _ ↦ by
        rw [stationaryDensityState_def, eulerFlux_primToCons_two hγ' (ne_of_gt (hρ _))]
        ext i; fin_cases i <;> simp, by simp⟩

/-! ### 5. Galilean-invariant 3D Shu-type isentropic vortex -/

/-- Temperature profile $T(\xi, \eta) = 1 - \frac{(\gamma - 1)\varepsilon^2}{8 \gamma \pi^2}
\exp(1 - (\xi^2 + \eta^2))$ of the 3D Galilean-invariant Shu-type isentropic vortex. -/
def shuVortexTemp (γ ε : ℝ) (uInf : Fin 3 → ℝ) (x₀ y₀ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  let ξ := x 0 - x₀ - uInf 0 * t; let η := x 1 - y₀ - uInf 1 * t
  1 + -((γ - 1) * ε ^ 2) / (8 * γ * Real.pi ^ 2) * Real.exp (1 - (ξ ^ 2 + η ^ 2))

/-- Primitive state $V = (\rho, u, v, w, p)$ of the 3D Galilean-invariant Shu-type isentropic
vortex with circulation strength $\varepsilon$, background velocity $u_\infty$, and initial center
$(x_0, y_0)$. -/
def shuVortexPrim (γ ε : ℝ) (uInf : Fin 3 → ℝ) (x₀ y₀ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    Fin 5 → ℝ :=
  let ξ := x 0 - x₀ - uInf 0 * t; let η := x 1 - y₀ - uInf 1 * t
  let T := shuVortexTemp γ ε uInf x₀ y₀ x t
  let β := ε / (2 * Real.pi); let E := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2)
  ![T ^ (1 / (γ - 1)), uInf 0 - β * E * η, uInf 1 + β * E * ξ, uInf 2, T ^ (γ / (γ - 1))]

/-- Conservative state $Q = \mathrm{primToCons}_\gamma(V)$ of the 3D Shu-type isentropic vortex. -/
def shuVortex (γ ε : ℝ) (uInf : Fin 3 → ℝ) (x₀ y₀ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) : Fin 5 → ℝ :=
  primToCons γ (shuVortexPrim γ ε uInf x₀ y₀ x t)

theorem shuVortexTemp_def (γ ε : ℝ) (uInf : Fin 3 → ℝ) (x₀ y₀ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    shuVortexTemp γ ε uInf x₀ y₀ x t =
      1 + -((γ - 1) * ε ^ 2) / (8 * γ * Real.pi ^ 2) *
        Real.exp (1 - ((x 0 - x₀ - uInf 0 * t) ^ 2 + (x 1 - y₀ - uInf 1 * t) ^ 2)) := rfl

theorem shuVortexPrim_def (γ ε : ℝ) (uInf : Fin 3 → ℝ) (x₀ y₀ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    let ξ := x 0 - x₀ - uInf 0 * t; let η := x 1 - y₀ - uInf 1 * t
    let T := shuVortexTemp γ ε uInf x₀ y₀ x t; let E := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2)
    shuVortexPrim γ ε uInf x₀ y₀ x t = ![T ^ (1 / (γ - 1)), uInf 0 - ε / (2 * Real.pi) * E * η,
      uInf 1 + ε / (2 * Real.pi) * E * ξ, uInf 2, T ^ (γ / (γ - 1))] := rfl

theorem shuVortex_def (γ ε : ℝ) (uInf : Fin 3 → ℝ) (x₀ y₀ : ℝ) (x : Fin 3 → ℝ) (t : ℝ) :
    shuVortex γ ε uInf x₀ y₀ x t = primToCons γ (shuVortexPrim γ ε uInf x₀ y₀ x t) := rfl

private def shuT2d (γ ε ξ η : ℝ) : ℝ :=
  1 + -((γ - 1) * ε ^ 2) / (8 * γ * Real.pi ^ 2) * Real.exp (1 - (ξ ^ 2 + η ^ 2))

private def shuState2d (γ ε : ℝ) (uInf : Fin 3 → ℝ) (ξ η : ℝ) : Fin 5 → ℝ :=
  let T := shuT2d γ ε ξ η; let E := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2); let β := ε / (2 * Real.pi)
  primToCons γ ![T ^ (1 / (γ - 1)), uInf 0 - β * E * η, uInf 1 + β * E * ξ, uInf 2,
    T ^ (γ / (γ - 1))]

private lemma shuT2d_pos {γ ε : ℝ} (hγ : 1 < γ)
    (hε : (γ - 1) * ε ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) (ξ η : ℝ) :
    0 < shuT2d γ ε ξ η := by
  have hγ_pos : 0 < γ := lt_trans zero_lt_one hγ
  have hden : 0 < 8 * γ * Real.pi ^ 2 := by positivity
  have hexp : Real.exp (1 - (ξ ^ 2 + η ^ 2)) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ξ, sq_nonneg η])
  have hnum : (γ - 1) * ε ^ 2 * Real.exp (1 - (ξ ^ 2 + η ^ 2)) < 8 * γ * Real.pi ^ 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left hexp (mul_nonneg (by linarith) (sq_nonneg ε))) hε
  rw [shuT2d, neg_div, neg_mul, ← sub_eq_add_neg, sub_pos, div_mul_eq_mul_div, div_lt_one hden]
  exact hnum

/-- Strict global positivity of the Shu vortex temperature field under the sharp amplitude bound
$(\gamma - 1) \varepsilon^2 e < 8 \gamma \pi^2$. -/
theorem shuVortexTemp_pos {γ ε : ℝ} {uInf : Fin 3 → ℝ} {x₀ y₀ : ℝ}
    (hγ : 1 < γ) (hε : (γ - 1) * ε ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2)
    (x : Fin 3 → ℝ) (t : ℝ) : 0 < shuVortexTemp γ ε uInf x₀ y₀ x t := shuT2d_pos hγ hε _ _

/-- Global physical admissibility of the 3D Shu-type isentropic vortex on
$\mathbb{R}^3 \times \mathbb{R}$. -/
theorem shuVortex_isPhysical {γ ε : ℝ} {uInf : Fin 3 → ℝ} {x₀ y₀ : ℝ}
    (hγ : 1 < γ) (hε : (γ - 1) * ε ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2)
    (x : Fin 3 → ℝ) (t : ℝ) : IsPhysical γ (shuVortex γ ε uInf x₀ y₀ x t) := by
  rw [shuVortex_def, isPhysical_primToCons_iff]
  have hT := shuVortexTemp_pos (uInf := uInf) (x₀ := x₀) (y₀ := y₀) hγ hε x t
  exact ⟨hγ, Real.rpow_pos_of_pos hT _, Real.rpow_pos_of_pos hT _⟩

private lemma hasDerivAt_eq {f : ℝ → ℝ} {a b s : ℝ} (hf : HasDerivAt f a s) (h : a = b) :
    HasDerivAt f b s := h ▸ hf

private lemma hasDerivAt_sq {f : ℝ → ℝ} {a s : ℝ} (hf : HasDerivAt f a s) :
    HasDerivAt (fun r ↦ f r ^ 2) (2 * f s * a) s := hasDerivAt_eq (hf.pow 2) (by norm_num)

private lemma hasDerivAt_vec5 {f : ℝ → Fin 5 → ℝ} {a0 a1 a2 a3 a4 s : ℝ}
    (h0 : HasDerivAt (fun r ↦ f r 0) a0 s) (h1 : HasDerivAt (fun r ↦ f r 1) a1 s)
    (h2 : HasDerivAt (fun r ↦ f r 2) a2 s) (h3 : HasDerivAt (fun r ↦ f r 3) a3 s)
    (h4 : HasDerivAt (fun r ↦ f r 4) a4 s) : HasDerivAt f ![a0, a1, a2, a3, a4] s := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> assumption

private lemma hasDerivAt_prim_flux {γ : ℝ} (hγ : γ ≠ 1) {ρ u v p : ℝ → ℝ}
    {w dρ du dv dp s : ℝ} (hρ_ne : ∀ r, ρ r ≠ 0) (hρ : HasDerivAt ρ dρ s)
    (hu : HasDerivAt u du s) (hv : HasDerivAt v dv s) (hp : HasDerivAt p dp s) :
    let Q r := primToCons γ ![ρ r, u r, v r, w, p r]
    let E := p s / (γ - 1) + ρ s * (u s ^ 2 + v s ^ 2 + w ^ 2) / 2
    let dE := dp / (γ - 1) +
      (dρ * (u s ^ 2 + v s ^ 2 + w ^ 2) + ρ s * (2 * u s * du + 2 * v s * dv)) / 2
    HasDerivAt Q ![dρ, dρ * u s + ρ s * du, dρ * v s + ρ s * dv, dρ * w, dE] s ∧
    HasDerivAt (fun r ↦ eulerFlux γ (Q r) 0)
      ![dρ * u s + ρ s * du, dρ * u s ^ 2 + ρ s * (2 * u s * du) + dp,
        (dρ * u s + ρ s * du) * v s + ρ s * u s * dv, (dρ * u s + ρ s * du) * w,
        du * (E + p s) + u s * (dE + dp)] s ∧
    HasDerivAt (fun r ↦ eulerFlux γ (Q r) 1)
      ![dρ * v s + ρ s * dv, (dρ * v s + ρ s * dv) * u s + ρ s * v s * du,
        dρ * v s ^ 2 + ρ s * (2 * v s * dv) + dp, (dρ * v s + ρ s * dv) * w,
        dv * (E + p s) + v s * (dE + dp)] s := by
  have hu2 := hasDerivAt_sq hu; have hv2 := hasDerivAt_sq hv
  have hE : HasDerivAt (fun r ↦ p r / (γ - 1) + ρ r * (u r ^ 2 + v r ^ 2 + w ^ 2) / 2)
      (dp / (γ - 1) + (dρ * (u s ^ 2 + v s ^ 2 + w ^ 2) +
        ρ s * (2 * u s * du + 2 * v s * dv)) / 2) s :=
    hasDerivAt_eq ((hp.div_const (γ - 1)).add
      ((hρ.mul ((hu2.add hv2).add (hasDerivAt_const s (w ^ 2)))).div_const 2)) (by dsimp; ring)
  refine ⟨hasDerivAt_vec5 hρ (hρ.mul hu) (hρ.mul hv) (hρ.mul_const w) hE, ?_, ?_⟩
  · simp_rw [eulerFlux_primToCons_zero hγ (hρ_ne _)]
    exact hasDerivAt_vec5 (hρ.mul hu) ((hρ.mul hu2).add hp) ((hρ.mul hu).mul hv)
      ((hρ.mul hu).mul_const w) (hu.mul (hE.add hp))
  · simp_rw [eulerFlux_primToCons_one hγ (hρ_ne _)]
    exact hasDerivAt_vec5 (hρ.mul hv) ((hρ.mul hv).mul hu) ((hρ.mul hv2).add hp)
      ((hρ.mul hv).mul_const w) (hv.mul (hE.add hp))

private def shuDeriv (γ ρ dρ0 u0 u1 w p E β ξ η dξ dη : ℝ) :
    (Fin 5 → ℝ) × (Fin 5 → ℝ) × (Fin 5 → ℝ) :=
  let u := u0 - β * E * η; let v := u1 + β * E * ξ; let dE := -(ξ * dξ + η * dη) * E
  let dρ := dρ0 * (ξ * dξ + η * dη); let dp := ρ * β ^ 2 * E ^ 2 * (ξ * dξ + η * dη)
  let du := -(β * (dE * η + E * dη)); let dv := β * (dE * ξ + E * dξ)
  let Etot := p / (γ - 1) + ρ * (u ^ 2 + v ^ 2 + w ^ 2) / 2
  let dEtot := dp / (γ - 1) +
    (dρ * (u ^ 2 + v ^ 2 + w ^ 2) + ρ * (2 * u * du + 2 * v * dv)) / 2
  (![dρ, dρ * u + ρ * du, dρ * v + ρ * dv, dρ * w, dEtot],
   ![dρ * u + ρ * du, dρ * u ^ 2 + ρ * (2 * u * du) + dp,
     (dρ * u + ρ * du) * v + ρ * u * dv, (dρ * u + ρ * du) * w,
     du * (Etot + p) + u * (dEtot + dp)],
   ![dρ * v + ρ * dv, (dρ * v + ρ * dv) * u + ρ * v * du,
     dρ * v ^ 2 + ρ * (2 * v * dv) + dp, (dρ * v + ρ * dv) * w,
     dv * (Etot + p) + v * (dEtot + dp)])

private lemma shu_pde_cancel (γ ρ dρ0 u0 u1 w p E β ξ η : ℝ) :
    (shuDeriv γ ρ dρ0 u0 u1 w p E β ξ η (-u0) (-u1)).1 +
      ((shuDeriv γ ρ dρ0 u0 u1 w p E β ξ η 1 0).2.1 +
        (shuDeriv γ ρ dρ0 u0 u1 w p E β ξ η 0 1).2.2) = 0 := by
  ext i; fin_cases i <;> simp [shuDeriv] <;> ring

private lemma hasDerivAt_shuState2d (γ ε : ℝ) (uInf : Fin 3 → ℝ)
    {dξ dη : ℝ} {fξ fη : ℝ → ℝ} {s : ℝ} (hξ : HasDerivAt fξ dξ s) (hη : HasDerivAt fη dη s)
    (hγ : 1 < γ) (hε : (γ - 1) * ε ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) :
    let ξ := fξ s; let η := fη s
    let E := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2); let β := ε / (2 * Real.pi)
    let T := shuT2d γ ε ξ η
    let dρ0 := 1 / (γ - 1) * T ^ (1 / (γ - 1) - 1) * ((γ - 1) / γ * β ^ 2 * E ^ 2)
    let D := shuDeriv γ (T ^ (1 / (γ - 1))) dρ0 (uInf 0) (uInf 1) (uInf 2)
      (T ^ (γ / (γ - 1))) E β ξ η dξ dη
    HasDerivAt (fun r ↦ shuState2d γ ε uInf (fξ r) (fη r)) D.1 s ∧
    HasDerivAt (fun r ↦ eulerFlux γ (shuState2d γ ε uInf (fξ r) (fη r)) 0) D.2.1 s ∧
    HasDerivAt (fun r ↦ eulerFlux γ (shuState2d γ ε uInf (fξ r) (fη r)) 1) D.2.2 s := by
  let ξ := fξ s; let η := fη s; let E := Real.exp ((1 - (ξ ^ 2 + η ^ 2)) / 2)
  let β := ε / (2 * Real.pi); let T := shuT2d γ ε ξ η
  have hγ_ne : γ ≠ 0 := ne_of_gt (lt_trans zero_lt_one hγ)
  have hγ1 : γ - 1 ≠ 0 := ne_of_gt (sub_pos.mpr hγ)
  have hπ : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hT_pos : ∀ r, 0 < shuT2d γ ε (fξ r) (fη r) := fun r ↦ shuT2d_pos hγ hε (fξ r) (fη r)
  have hr2 : HasDerivAt (fun r ↦ fξ r ^ 2 + fη r ^ 2) (2 * ξ * dξ + 2 * η * dη) s :=
    (hasDerivAt_sq hξ).add (hasDerivAt_sq hη)
  have hE : HasDerivAt (fun r ↦ Real.exp ((1 - (fξ r ^ 2 + fη r ^ 2)) / 2))
      (-(ξ * dξ + η * dη) * E) s := hasDerivAt_eq (((hr2.const_sub 1).div_const 2).exp) (by ring)
  have hEsq : E ^ 2 = Real.exp (1 - (ξ ^ 2 + η ^ 2)) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hT : HasDerivAt (fun r ↦ shuT2d γ ε (fξ r) (fη r))
      ((γ - 1) / γ * β ^ 2 * E ^ 2 * (ξ * dξ + η * dη)) s :=
    hasDerivAt_eq ((((hr2.const_sub 1).exp).const_mul
      (-((γ - 1) * ε ^ 2) / (8 * γ * Real.pi ^ 2))).const_add 1)
      (by rw [hEsq]; dsimp only [ξ, η, β]; field_simp [hγ_ne, hπ]; ring)
  have hρ : HasDerivAt (fun r ↦ shuT2d γ ε (fξ r) (fη r) ^ (1 / (γ - 1)))
      (1 / (γ - 1) * T ^ (1 / (γ - 1) - 1) * ((γ - 1) / γ * β ^ 2 * E ^ 2) *
        (ξ * dξ + η * dη)) s :=
    hasDerivAt_eq (hT.rpow_const (p := 1 / (γ - 1)) (Or.inl (ne_of_gt (hT_pos s)))) (by ring)
  have hp : HasDerivAt (fun r ↦ shuT2d γ ε (fξ r) (fη r) ^ (γ / (γ - 1)))
      (T ^ (1 / (γ - 1)) * β ^ 2 * E ^ 2 * (ξ * dξ + η * dη)) s := by
    have h := hT.rpow_const (p := γ / (γ - 1)) (Or.inl (ne_of_gt (hT_pos s)))
    rw [show γ / (γ - 1) - 1 = 1 / (γ - 1) by field_simp [hγ1]; ring] at h
    exact hasDerivAt_eq h (by dsimp only [T, ξ, η]; field_simp [hγ1, hγ_ne])
  have hu : HasDerivAt (fun r ↦ uInf 0 - β * Real.exp ((1 - (fξ r ^ 2 + fη r ^ 2)) / 2) * fη r)
      (-(β * ((-(ξ * dξ + η * dη) * E) * η + E * dη))) s :=
    hasDerivAt_eq (((hE.const_mul β).mul hη).const_sub (uInf 0)) (by ring)
  have hv : HasDerivAt (fun r ↦ uInf 1 + β * Real.exp ((1 - (fξ r ^ 2 + fη r ^ 2)) / 2) * fξ r)
      (β * ((-(ξ * dξ + η * dη) * E) * ξ + E * dξ)) s :=
    hasDerivAt_eq (((hE.const_mul β).mul hξ).const_add (uInf 1)) (by ring)
  exact hasDerivAt_prim_flux (ne_of_gt hγ)
    (fun r ↦ ne_of_gt (Real.rpow_pos_of_pos (hT_pos r) _)) hρ hu hv hp

/-- **Exact 3D Galilean-invariant Shu-type isentropic vortex solution**: for every $\gamma > 1$,
$\varepsilon \in \mathbb{R}$, $u_\infty \in \mathbb{R}^3$, and $(x_0, y_0) \in \mathbb{R}^2$
satisfying $(\gamma - 1) \varepsilon^2 e < 8 \gamma \pi^2$, `shuVortex γ ε uInf x₀ y₀` is an
exact classical solution of the 3D compressible Euler equations on
$\mathbb{R}^3 \times \mathbb{R}$. -/
theorem shuVortex_isClassicalEulerSolution {γ ε : ℝ} {uInf : Fin 3 → ℝ} {x₀ y₀ : ℝ}
    (hγ : 1 < γ) (hε : (γ - 1) * ε ^ 2 * Real.exp 1 < 8 * γ * Real.pi ^ 2) :
    IsClassicalEulerSolution γ (shuVortex γ ε uInf x₀ y₀) Set.univ := by
  intro x t _
  have hphys := shuVortex_isPhysical (uInf := uInf) (x₀ := x₀) (y₀ := y₀) hγ hε x t
  set ξ := x 0 - x₀ - uInf 0 * t; set η := x 1 - y₀ - uInf 1 * t
  have hdt := (hasDerivAt_shuState2d γ ε uInf
    (fξ := fun s ↦ x 0 - x₀ - uInf 0 * s) (fη := fun s ↦ x 1 - y₀ - uInf 1 * s) (s := t)
    (by simpa using ((hasDerivAt_id t).const_mul (uInf 0)).const_sub (x 0 - x₀))
    (by simpa using ((hasDerivAt_id t).const_mul (uInf 1)).const_sub (x 1 - y₀)) hγ hε).1
  have hdx0 := (hasDerivAt_shuState2d γ ε uInf (fξ := fun s ↦ s - x₀ - uInf 0 * t)
    (fη := fun _ ↦ η) (s := x 0)
    (by simpa using ((hasDerivAt_id (x 0)).sub_const x₀).sub_const (uInf 0 * t))
    (hasDerivAt_const (x 0) η) hγ hε).2.1
  have hdx1 := (hasDerivAt_shuState2d γ ε uInf (fξ := fun _ ↦ ξ)
    (fη := fun s ↦ s - y₀ - uInf 1 * t) (s := x 1) (hasDerivAt_const (x 1) ξ)
    (by simpa using ((hasDerivAt_id (x 1)).sub_const y₀).sub_const (uInf 1 * t)) hγ hε).2.2
  have hdx2 : HasDerivAt (fun s ↦ eulerFlux γ
      (shuVortex γ ε uInf x₀ y₀ (Function.update x 2 s) t) 2) 0 (x 2) := by
    rw [show (fun s ↦ eulerFlux γ (shuVortex γ ε uInf x₀ y₀ (Function.update x 2 s) t) 2) =
        fun _ ↦ eulerFlux γ (shuVortex γ ε uInf x₀ y₀ x t) 2 from by
      ext s i; simp [shuVortex, shuVortexPrim, shuVortexTemp, Function.update]]
    exact hasDerivAt_const (x 2) _
  change HasDerivAt (fun s ↦ shuVortex γ ε uInf x₀ y₀ x s) _ t at hdt
  rw [show (fun r ↦ eulerFlux γ (shuState2d γ ε uInf (r - x₀ - uInf 0 * t) η) 0) =
      fun s ↦ eulerFlux γ (shuVortex γ ε uInf x₀ y₀ (Function.update x 0 s) t) 0 from by
    ext s i; simp [shuVortex, shuVortexPrim, shuVortexTemp, shuState2d, shuT2d, Function.update, η]]
    at hdx0
  rw [show (fun r ↦ eulerFlux γ (shuState2d γ ε uInf ξ (r - y₀ - uInf 1 * t)) 1) =
      fun s ↦ eulerFlux γ (shuVortex γ ε uInf x₀ y₀ (Function.update x 1 s) t) 1 from by
    ext s i; simp [shuVortex, shuVortexPrim, shuVortexTemp, shuState2d, shuT2d, Function.update, ξ]]
    at hdx1
  refine ⟨hphys, hdt.differentiableAt, fun j ↦ match j with
    | 0 => hdx0.differentiableAt | 1 => hdx1.differentiableAt | 2 => hdx2.differentiableAt, ?_⟩
  rw [Fin.sum_univ_three, hdt.deriv, hdx0.deriv, hdx1.deriv, hdx2.deriv, add_zero]
  exact shu_pde_cancel _ _ _ _ _ _ _ _ _ ξ η
end ClassicalSolutions

/-! ### 6. Non-vacuity and non-tautology witnesses -/

section Witnesses
private lemma shuVortex_param_bound_air_five :
    ((7 / 5 : ℝ) - 1) * (5 : ℝ) ^ 2 * Real.exp 1 < 8 * (7 / 5) * Real.pi ^ 2 := by
  nlinarith [Real.exp_one_lt_d9, Real.pi_gt_three]

/-- Non-vacuity witness: stationary ($\mathbf{u}_\infty = 0$) 3D Shu vortex in air. -/
theorem shuVortex_air_stationary_isClassicalEulerSolution :
    IsClassicalEulerSolution (7 / 5) (shuVortex (7 / 5) 5 0 0 0) Set.univ :=
  shuVortex_isClassicalEulerSolution (by norm_num) shuVortex_param_bound_air_five

/-- Non-vacuity witness: translating ($\mathbf{u}_\infty = (1, 1, 0)$) 3D Shu vortex in air. -/
theorem shuVortex_air_translating_isClassicalEulerSolution :
    IsClassicalEulerSolution (7 / 5) (shuVortex (7 / 5) 5 ![1, 1, 0] 0 0) Set.univ :=
  shuVortex_isClassicalEulerSolution (by norm_num) shuVortex_param_bound_air_five

/-- Non-vacuity witness for hyperbolicity on quiescent air and unit normal $e_1 = (1, 0, 0)$. -/
theorem exists_hyperbolic_eigenbasis_witness :
    let Q := primToCons (7 / 5) ![1, 0, 0, 0, 1]; let n : Fin 3 → ℝ := ![1, 0, 0]
    IsPhysical (7 / 5) Q ∧ ∃ R : Fin 5 → Fin 5 → ℝ, LinearIndependent ℝ R ∧
      ∀ k : Fin 5, normalFluxJacobian (7 / 5) Q n *ᵥ R k =
        eulerEigenvalues (7 / 5) Q n k • R k := by
  have hQ : IsPhysical (7 / 5) (primToCons (7 / 5) ![1, 0, 0, 0, 1]) :=
    isPhysical_primToCons_iff.mpr (by norm_num)
  exact ⟨hQ, exists_hyperbolic_eigenbasis hQ (by simp [dotProduct, Fin.sum_univ_three])⟩

/-- Non-tautology witness: the zero conservative state is not physically admissible. -/
theorem not_isPhysical_zero : ¬ IsPhysical (7 / 5) 0 := by rintro ⟨_, hρ, _⟩; exact lt_irrefl 0 hρ

/-- Non-tautology witness: positive density with zero pressure is not physically admissible. -/
theorem not_isPhysical_zero_pressure : ¬ IsPhysical (7 / 5) ![1, 0, 0, 0, 0] := by
  rintro ⟨_, _, hp⟩; simp [pressure_def, kineticEnergy_def] at hp

/-- Non-tautology witness: quiescent state with $\rho(t) = 1 + t^2$ fails the Euler PDE. -/
theorem not_isClassicalEulerSolution_time_varying_density :
    ¬ IsClassicalEulerSolution (7 / 5) (fun _ t ↦ primToCons (7 / 5) ![1 + t ^ 2, 0, 0, 0, 1])
      Set.univ := by
  intro hsol; rcases hsol 0 1 (Set.mem_univ _) with ⟨_, _, _, hpde⟩
  have hdt : HasDerivAt (fun s : ℝ ↦ primToCons (7 / 5) ![1 + s ^ 2, 0, 0, 0, 1])
      ![2, 0, 0, 0, 0] 1 :=
    hasDerivAt_vec5
      (by simpa [primToCons_zero] using (hasDerivAt_sq (hasDerivAt_id (1 : ℝ))).const_add (1 : ℝ))
      (by simpa [primToCons_one] using hasDerivAt_const (1 : ℝ) (0 : ℝ))
      (by simpa [primToCons_two] using hasDerivAt_const (1 : ℝ) (0 : ℝ))
      (by simpa [primToCons_three] using hasDerivAt_const (1 : ℝ) (0 : ℝ))
      (by simpa [primToCons_four] using hasDerivAt_const (1 : ℝ) ((1 : ℝ) / (7 / 5 - 1)))
  have h0 := congr_fun hpde 0; rw [hdt.deriv] at h0; simp at h0
end Witnesses
end TauCeti.PDE.CompressibleEuler
