module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# One-Dimensional Saint-Venant Shallow Water Equations

Analytical, algebraic, and differential infrastructure for the one-dimensional Saint-Venant
shallow-water balance laws over variable bottom topography $Z$ with Manning bed friction on
canonical carriers (`Fin 2 → ℝ` for states, `ℝ → ℝ` for spatial profiles, and
`ℝ → ℝ → ℝ` for time-space fields): conservative, primitive, and equilibrium state
transformations, physical flux and topographic/Manning source terms, exact Fréchet derivatives
of the flux and state maps, similarity between conservative and primitive quasilinear Jacobians,
explicit hyperbolic eigendecomposition, Froude regime characterizations, pointwise chain-rule
equivalences among conservative, primitive, and equilibrium PDE forms, smooth moving-water and
lake-at-rest equilibria, and the frictionless cubic depth-energy relation.

## Main declarations

* States & accessors: `depth`, `discharge`, `velocity`, `consVelocity`, `surfaceElevation`,
  `primToCons`, `consToPrim`, `primToCons_consToPrim`, `consToPrim_primToCons`.
* Flux, sources & equilibrium variables: `swFlux`, `swFlux_primToCons`, `swTopographySource`,
  `swManningSource`, `swManningSource_zero_friction`, `swManningSource_prim`,
  `equilibriumTotalHead`, `equilibriumVars`.
* Hyperbolicity & Froude regimes: `waveSpeed`, `waveSpeed_pos`, `waveSpeed_sq`, `swEigenvalues`,
  `swFluxJacobian`, `det_swFluxJacobian`, `trace_swFluxJacobian`, `hasDerivAt_swFluxJacobian`,
  `hasFDerivAt_swFlux`, `swPrimJacobian`, `primToConsJacobian`,
  `consToPrimJacobian`, `hasFDerivAt_primToCons`, `hasFDerivAt_consToPrim`,
  `swFluxJacobian_mul_primToConsJacobian`, `swFluxJacobian_eq_conj`, `swPrimJacobian_eq_conj`,
  `swEigenvectors`, `swEigenvectorsInv`, `swEigenvectors_mul_inv`, `swEigenvectorsInv_mul`,
  `swPrimJacobian_mulVec_swEigenvectors`, `swPrimJacobian_eq_diagonalization`,
  `swFluxJacobian_eq_diagonalization`, `linearIndependent_swEigenvectors`, `froudeNumber`,
  `froudeNumber_lt_one_iff`, `one_lt_froudeNumber_iff`, `froudeNumber_eq_one_iff`.
* PDE equivalences & equilibria: `mass_continuity_eq_prim`,
  `momentum_flux_div_decomp`, `momentum_balance_eq_equilibrium`,
  `momentum_balance_eq_prim`, `steady_source_decomp`,
  `steady_momentum_balance_of_equilibrium`, `steady_manning_balance_of_equilibrium`,
  `steady_momentum_balance_iff_equilibrium`, `equilibriumVars_still_water`,
  `cubic_depth_energy_iff`, `not_steady_balance_sloping_flat_depth`.

## References

* Remi Abgrall, Yongle Liu, *A New Approach for Designing Well-Balanced Schemes for the Shallow
  Water Equations: A Combination of Conservative and Primitive Formulations*, arXiv:2304.07809
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
namespace PaperLib.PDE.ShallowWater
open Matrix

/-! ### 1. Conservative and primitive states, accessors, and transformations -/

section States

/-- Water depth $h = W_0$ of a shallow-water state $W \in \mathbb{R}^2$. -/
@[expose] def depth (W : Fin 2 → ℝ) : ℝ := W 0

/-- Discharge $q = U_1$ of a conservative shallow-water state $U = (h, q) \in \mathbb{R}^2$. -/
@[expose] def discharge (U : Fin 2 → ℝ) : ℝ := U 1

/-- Fluid velocity $u = V_1$ of a primitive shallow-water state $V = (h, u) \in \mathbb{R}^2$. -/
@[expose] def velocity (V : Fin 2 → ℝ) : ℝ := V 1

/-- Fluid velocity $u = U_1 / U_0$ extracted from a conservative state $U = (h, q)$. -/
@[expose] def consVelocity (U : Fin 2 → ℝ) : ℝ := U 1 / U 0

/-- Free-surface elevation $w = W_0 + Z$ above bottom elevation $Z \in \mathbb{R}$. -/
@[expose] def surfaceElevation (Z : ℝ) (W : Fin 2 → ℝ) : ℝ := W 0 + Z

/-- Transformation $\Phi(h, u) = (h, h u)$ from primitive to conservative variables on
$\mathbb{R}^2$. -/
@[expose] def primToCons (V : Fin 2 → ℝ) : Fin 2 → ℝ := ![V 0, V 0 * V 1]

/-- Transformation $\Psi(h, q) = (h, q / h)$ from conservative to primitive variables on
$\mathbb{R}^2$. -/
@[expose] def consToPrim (U : Fin 2 → ℝ) : Fin 2 → ℝ := ![U 0, U 1 / U 0]

section
variable (Z : ℝ) (W U V : Fin 2 → ℝ)

theorem depth_def : depth W = W 0 := rfl

theorem discharge_def : discharge U = U 1 := rfl

theorem velocity_def : velocity V = V 1 := rfl

theorem consVelocity_def : consVelocity U = U 1 / U 0 := rfl

theorem surfaceElevation_def : surfaceElevation Z W = W 0 + Z := rfl

theorem primToCons_def : primToCons V = ![V 0, V 0 * V 1] := rfl

theorem consToPrim_def : consToPrim U = ![U 0, U 1 / U 0] := rfl

@[simp, grind =] theorem primToCons_zero : primToCons V 0 = V 0 := rfl

@[simp, grind =] theorem primToCons_one : primToCons V 1 = V 0 * V 1 := rfl

@[simp, grind =] theorem consToPrim_zero : consToPrim U 0 = U 0 := rfl

@[simp, grind =] theorem consToPrim_one : consToPrim U 1 = U 1 / U 0 := rfl

@[simp, grind =] theorem depth_primToCons : depth (primToCons V) = V 0 := rfl

@[simp, grind =] theorem depth_consToPrim : depth (consToPrim U) = U 0 := rfl

@[simp, grind =] theorem discharge_primToCons : discharge (primToCons V) = V 0 * V 1 := rfl

@[simp, grind =] theorem velocity_consToPrim : velocity (consToPrim U) = U 1 / U 0 := rfl

@[simp, grind =] theorem surfaceElevation_primToCons :
    surfaceElevation Z (primToCons V) = V 0 + Z := rfl

@[simp, grind =] theorem surfaceElevation_consToPrim :
    surfaceElevation Z (consToPrim U) = U 0 + Z := rfl
end

/-- Conservative velocity recovers the primitive velocity whenever water depth is nonzero. -/
theorem consVelocity_primToCons {V : Fin 2 → ℝ} (h : V 0 ≠ 0) :
    consVelocity (primToCons V) = V 1 := by
  rw [consVelocity_def, primToCons_zero, primToCons_one, mul_div_cancel_left₀ _ h]

/-- Exact inversion $\Phi(\Psi(U)) = U$ for every conservative state $U$ with $U_0 \neq 0$. -/
theorem primToCons_consToPrim {U : Fin 2 → ℝ} (h : U 0 ≠ 0) :
    primToCons (consToPrim U) = U := by
  ext i; fin_cases i <;> simp [mul_div_cancel₀ _ h]

/-- Exact inversion $\Psi(\Phi(V)) = V$ for every primitive state $V$ with $V_0 \neq 0$. -/
theorem consToPrim_primToCons {V : Fin 2 → ℝ} (h : V 0 ≠ 0) :
    consToPrim (primToCons V) = V := by
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ h]

end States

/-! ### 2. Flux, topographic and Manning source terms, and equilibrium variables -/

section FluxAndSources

/-- Conservative 1D shallow-water physical flux
$F_g(h, q) = \bigl(q, q^2 / h + \frac{g}{2} h^2\bigr)$. -/
@[expose] def swFlux (g : ℝ) (U : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![U 1, U 1 ^ 2 / U 0 + g / 2 * U 0 ^ 2]

/-- Topographic bed-slope source vector $(0, -g h Z_x)$ in conservative variables. -/
@[expose] def swTopographySource (g Zx : ℝ) (h : ℝ) : Fin 2 → ℝ :=
  ![0, -g * h * Zx]

/-- Scalar Manning bed-friction momentum source $-(g n^2 / h^{7/3}) |q| q$. -/
@[expose] def swManningSource (g n q h : ℝ) : ℝ :=
  -(g * n ^ 2 / h ^ ((7 : ℝ) / 3)) * |q| * q

/-- Equilibrium total head $E = \frac{1}{2} u^2 + g(h + Z) + Q$ of a primitive state $V = (h, u)$
over bottom elevation $Z$ with friction head potential $Q$. -/
@[expose] def equilibriumTotalHead (g Z Q : ℝ) (V : Fin 2 → ℝ) : ℝ :=
  V 1 ^ 2 / 2 + g * (V 0 + Z) + Q

/-- Equilibrium variable vector $(q, E) = (h u, E_{g, Z, Q}(V))$ of a primitive state $V$. -/
@[expose] def equilibriumVars (g Z Q : ℝ) (V : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![V 0 * V 1, equilibriumTotalHead g Z Q V]

section
variable (g n Z Zx Q q h : ℝ) (U V : Fin 2 → ℝ)

theorem swFlux_def : swFlux g U = ![U 1, U 1 ^ 2 / U 0 + g / 2 * U 0 ^ 2] := rfl

theorem swTopographySource_def : swTopographySource g Zx h = ![0, -g * h * Zx] := rfl

theorem swManningSource_def :
    swManningSource g n q h = -(g * n ^ 2 / h ^ ((7 : ℝ) / 3)) * |q| * q := rfl

theorem equilibriumTotalHead_def :
    equilibriumTotalHead g Z Q V = V 1 ^ 2 / 2 + g * (V 0 + Z) + Q := rfl

theorem equilibriumVars_def :
    equilibriumVars g Z Q V = ![V 0 * V 1, equilibriumTotalHead g Z Q V] := rfl

@[simp, grind =] theorem swFlux_zero : swFlux g U 0 = U 1 := rfl

@[simp, grind =] theorem swFlux_one : swFlux g U 1 = U 1 ^ 2 / U 0 + g / 2 * U 0 ^ 2 := rfl

@[simp, grind =] theorem swTopographySource_zero : swTopographySource g Zx h 0 = 0 := rfl

@[simp, grind =] theorem swTopographySource_one :
    swTopographySource g Zx h 1 = -g * h * Zx := rfl

@[simp, grind =] theorem equilibriumVars_zero : equilibriumVars g Z Q V 0 = V 0 * V 1 := rfl

@[simp, grind =] theorem equilibriumVars_one :
    equilibriumVars g Z Q V 1 = equilibriumTotalHead g Z Q V := rfl

/-- Manning friction vanishes identically when the roughness coefficient $n = 0$. -/
@[simp, grind =] theorem swManningSource_zero_friction : swManningSource g 0 q h = 0 := by
  simp [swManningSource_def]

/-- Manning friction vanishes identically at zero discharge $q = 0$. -/
@[simp, grind =] theorem swManningSource_zero_discharge : swManningSource g n 0 h = 0 := by
  simp [swManningSource_def]
end

private lemma vec2_ext {u v : Fin 2 → ℝ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1

/-- Primitive-variable representation of the shallow-water flux:
$F_g(\Phi(V)) = (h u, h u^2 + \frac{g}{2} h^2)$ whenever $V_0 \neq 0$. -/
theorem swFlux_primToCons (g : ℝ) {V : Fin 2 → ℝ} (h : V 0 ≠ 0) :
    swFlux g (primToCons V) = ![V 0 * V 1, V 0 * V 1 ^ 2 + g / 2 * V 0 ^ 2] := by
  refine vec2_ext rfl ?_
  simp only [swFlux_one, primToCons_zero, primToCons_one, cons_val_one, cons_val_zero]
  field_simp [h]

private lemma rpow_step_pos {h : ℝ} (hh : 0 < h) (a : ℝ) :
    h ^ (a + 1) = h ^ a * h ∧ h ^ a ≠ 0 :=
  ⟨by rw [Real.rpow_add hh, Real.rpow_one], ne_of_gt (Real.rpow_pos_of_pos hh a)⟩

/-- For $h > 0$, the conservative Manning source factors through the $h^{-10/3}$ friction-head
integrand: $S_{\mathrm{Man}}(g, n, q, h) = -h \bigl(\frac{g n^2}{h^{10/3}} |q| q\bigr)$. -/
theorem swManningSource_eq_neg_mul_ten_thirds {g n q h : ℝ} (hh : 0 < h) :
    swManningSource g n q h = -h * (g * n ^ 2 / h ^ ((10 : ℝ) / 3) * |q| * q) := by
  rcases rpow_step_pos hh ((7 : ℝ) / 3) with ⟨hpow, h73⟩
  have h10 : ((10 : ℝ) / 3) = (7 : ℝ) / 3 + 1 := by norm_num
  rw [swManningSource_def, h10, hpow]
  field_simp [ne_of_gt hh, h73]

/-- Exact Manning power-law reduction from conservative to primitive variables: when $h > 0$ and
$q = h u$, $-(g n^2 / h^{7/3}) |q| q = -h \bigl((g n^2 / h^{4/3}) |u| u\bigr)$. -/
theorem swManningSource_prim {g n q h u : ℝ} (hh : 0 < h) (hq : q = h * u) :
    swManningSource g n q h = -h * (g * n ^ 2 / h ^ ((4 : ℝ) / 3) * |u| * u) := by
  rcases rpow_step_pos hh ((4 : ℝ) / 3) with ⟨hpow, h43⟩
  have h7 : ((7 : ℝ) / 3) = (4 : ℝ) / 3 + 1 := by norm_num
  rw [swManningSource_def, hq, abs_mul, abs_of_pos hh, h7, hpow]
  field_simp [ne_of_gt hh, h43]

/-- For $h > 0$ and $q = h u$, the friction-head slope $(g n^2 / h^{10/3}) |q| q$ equals the
primitive Manning deceleration $(g n^2 / h^{4/3}) |u| u$. -/
theorem manning_slope_eq_prim {g n q h u : ℝ} (hh : 0 < h) (hq : q = h * u) :
    g * n ^ 2 / h ^ ((10 : ℝ) / 3) * |q| * q = g * n ^ 2 / h ^ ((4 : ℝ) / 3) * |u| * u := by
  have h1 := swManningSource_eq_neg_mul_ten_thirds (g := g) (n := n) (q := q) hh
  rw [swManningSource_prim hh hq] at h1
  exact mul_left_cancel₀ (neg_ne_zero.mpr (ne_of_gt hh)) h1.symm

end FluxAndSources

/-! ### 3. Hyperbolicity, flux and primitive Jacobians, eigendecomposition, and Froude regimes -/

section Hyperbolicity

/-- Gravity wave speed (shallow-water celerity) $c(g, h) = \sqrt{g h}$. -/
@[expose] def waveSpeed (g h : ℝ) : ℝ := Real.sqrt (g * h)

/-- Characteristic shallow-water speeds $(u - \sqrt{g h}, u + \sqrt{g h})$ at $V = (h, u)$. -/
@[expose] def swEigenvalues (g : ℝ) (V : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![V 1 - waveSpeed g (V 0), V 1 + waveSpeed g (V 0)]

/-- Conservative shallow-water flux Jacobian $A_g(V) = \begin{pmatrix} 0 & 1 \\ g h - u^2 & 2 u
\end{pmatrix}$ expressed in terms of the primitive state $V = (h, u)$. -/
@[expose] def swFluxJacobian (g : ℝ) (V : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![g * V 0 - V 1 ^ 2, 2 * V 1]]

/-- Quasilinear primitive shallow-water Jacobian $J_g(V) = \begin{pmatrix} u & h \\ g & u
\end{pmatrix}$ at $V = (h, u)$. -/
@[expose] def swPrimJacobian (g : ℝ) (V : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![V 1, V 0], ![g, V 1]]

/-- Jacobian matrix $P(V) = d\Phi(V) = \begin{pmatrix} 1 & 0 \\ u & h \end{pmatrix}$ of
`primToCons` at $V = (h, u)$. -/
@[expose] def primToConsJacobian (V : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![V 1, V 0]]

/-- Inverse Jacobian matrix $P^{-1}(V) = \begin{pmatrix} 1 & 0 \\ -u / h & 1 / h \end{pmatrix}$
associated with `consToPrim` at $V = (h, u)$. -/
@[expose] def consToPrimJacobian (V : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![-V 1 / V 0, 1 / V 0]]

/-- Right eigenvector matrix $\Upsilon_g(V) = \begin{pmatrix} -\sqrt{h / g} & \sqrt{h / g} \\
1 & 1 \end{pmatrix}$ of `swPrimJacobian g V`. -/
@[expose] def swEigenvectors (g : ℝ) (V : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-Real.sqrt (V 0 / g), Real.sqrt (V 0 / g)], ![1, 1]]

/-- Explicit inverse $\Upsilon_g^{-1}(V) = \begin{pmatrix} -\frac{1}{2}\sqrt{g / h} & \frac{1}{2} \\
\frac{1}{2}\sqrt{g / h} & \frac{1}{2} \end{pmatrix}$ of `swEigenvectors g V`. -/
@[expose] def swEigenvectorsInv (g : ℝ) (V : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![-Real.sqrt (g / V 0) / 2, 1 / 2], ![Real.sqrt (g / V 0) / 2, 1 / 2]]

/-- Dimensionless Froude number $\mathrm{Fr}_g(V) = |u| / \sqrt{g h}$ of $V = (h, u)$. -/
@[expose] def froudeNumber (g : ℝ) (V : Fin 2 → ℝ) : ℝ := |V 1| / waveSpeed g (V 0)

section
variable (g h : ℝ) (V : Fin 2 → ℝ)
theorem waveSpeed_def : waveSpeed g h = Real.sqrt (g * h) := rfl

/-- Nonnegativity of the gravity wave speed `waveSpeed g h` for all $g, h \in \mathbb{R}$. -/
theorem waveSpeed_nonneg : 0 ≤ waveSpeed g h := Real.sqrt_nonneg _

@[simp, grind =] theorem waveSpeed_zero_right : waveSpeed g 0 = 0 := by simp [waveSpeed_def]

@[simp, grind =] theorem waveSpeed_zero_left : waveSpeed 0 h = 0 := by simp [waveSpeed_def]

theorem swEigenvalues_def :
    swEigenvalues g V = ![V 1 - waveSpeed g (V 0), V 1 + waveSpeed g (V 0)] := rfl

@[simp, grind =] theorem swEigenvalues_zero :
    swEigenvalues g V 0 = V 1 - waveSpeed g (V 0) := rfl

@[simp, grind =] theorem swEigenvalues_one :
    swEigenvalues g V 1 = V 1 + waveSpeed g (V 0) := rfl

theorem swFluxJacobian_def :
    swFluxJacobian g V = Matrix.of ![![0, 1], ![g * V 0 - V 1 ^ 2, 2 * V 1]] := rfl

@[simp, grind =] theorem swFluxJacobian_zero_zero : swFluxJacobian g V 0 0 = 0 := rfl

@[simp, grind =] theorem swFluxJacobian_zero_one : swFluxJacobian g V 0 1 = 1 := rfl

@[simp, grind =] theorem swFluxJacobian_one_zero :
    swFluxJacobian g V 1 0 = g * V 0 - V 1 ^ 2 := rfl

@[simp, grind =] theorem swFluxJacobian_one_one : swFluxJacobian g V 1 1 = 2 * V 1 := rfl

theorem swPrimJacobian_def :
    swPrimJacobian g V = Matrix.of ![![V 1, V 0], ![g, V 1]] := rfl

@[simp, grind =] theorem swPrimJacobian_zero_zero : swPrimJacobian g V 0 0 = V 1 := rfl

@[simp, grind =] theorem swPrimJacobian_zero_one : swPrimJacobian g V 0 1 = V 0 := rfl

@[simp, grind =] theorem swPrimJacobian_one_zero : swPrimJacobian g V 1 0 = g := rfl

@[simp, grind =] theorem swPrimJacobian_one_one : swPrimJacobian g V 1 1 = V 1 := rfl

theorem primToConsJacobian_def :
    primToConsJacobian V = Matrix.of ![![1, 0], ![V 1, V 0]] := rfl

@[simp, grind =] theorem primToConsJacobian_zero_zero : primToConsJacobian V 0 0 = 1 := rfl

@[simp, grind =] theorem primToConsJacobian_zero_one : primToConsJacobian V 0 1 = 0 := rfl

@[simp, grind =] theorem primToConsJacobian_one_zero : primToConsJacobian V 1 0 = V 1 := rfl

@[simp, grind =] theorem primToConsJacobian_one_one : primToConsJacobian V 1 1 = V 0 := rfl

theorem consToPrimJacobian_def :
    consToPrimJacobian V = Matrix.of ![![1, 0], ![-V 1 / V 0, 1 / V 0]] := rfl

@[simp, grind =] theorem consToPrimJacobian_zero_zero : consToPrimJacobian V 0 0 = 1 := rfl

@[simp, grind =] theorem consToPrimJacobian_zero_one : consToPrimJacobian V 0 1 = 0 := rfl

@[simp, grind =] theorem consToPrimJacobian_one_zero :
    consToPrimJacobian V 1 0 = -V 1 / V 0 := rfl

@[simp, grind =] theorem consToPrimJacobian_one_one : consToPrimJacobian V 1 1 = 1 / V 0 := rfl

theorem swEigenvectors_def :
    swEigenvectors g V = Matrix.of ![![-Real.sqrt (V 0 / g), Real.sqrt (V 0 / g)], ![1, 1]] := rfl

@[simp, grind =] theorem swEigenvectors_zero_zero :
    swEigenvectors g V 0 0 = -Real.sqrt (V 0 / g) := rfl

@[simp, grind =] theorem swEigenvectors_zero_one :
    swEigenvectors g V 0 1 = Real.sqrt (V 0 / g) := rfl

@[simp, grind =] theorem swEigenvectors_one_zero : swEigenvectors g V 1 0 = 1 := rfl

@[simp, grind =] theorem swEigenvectors_one_one : swEigenvectors g V 1 1 = 1 := rfl

theorem swEigenvectorsInv_def :
    swEigenvectorsInv g V =
      Matrix.of ![![-Real.sqrt (g / V 0) / 2, 1 / 2], ![Real.sqrt (g / V 0) / 2, 1 / 2]] := rfl

@[simp, grind =] theorem swEigenvectorsInv_zero_zero :
    swEigenvectorsInv g V 0 0 = -Real.sqrt (g / V 0) / 2 := rfl

@[simp, grind =] theorem swEigenvectorsInv_zero_one : swEigenvectorsInv g V 0 1 = 1 / 2 := rfl

@[simp, grind =] theorem swEigenvectorsInv_one_zero :
    swEigenvectorsInv g V 1 0 = Real.sqrt (g / V 0) / 2 := rfl

@[simp, grind =] theorem swEigenvectorsInv_one_one : swEigenvectorsInv g V 1 1 = 1 / 2 := rfl

theorem froudeNumber_def : froudeNumber g V = |V 1| / waveSpeed g (V 0) := rfl

/-- Nonnegativity of `froudeNumber g V` for all $g \in \mathbb{R}$ and $V \in \mathbb{R}^2$. -/
theorem froudeNumber_nonneg : 0 ≤ froudeNumber g V :=
  div_nonneg (abs_nonneg _) (waveSpeed_nonneg g (V 0))
end

/-- Strict positivity of the gravity wave speed $c(g, h) = \sqrt{g h}$ when $g > 0$ and $h > 0$. -/
theorem waveSpeed_pos {g h : ℝ} (hg : 0 < g) (hh : 0 < h) : 0 < waveSpeed g h :=
  Real.sqrt_pos.mpr (mul_pos hg hh)

/-- Square of the gravity wave speed for nonnegative $g$ and $h$. -/
theorem waveSpeed_sq {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) : waveSpeed g h ^ 2 = g * h :=
  Real.sq_sqrt (mul_nonneg hg hh)

/-- Strict separation $\lambda_0(g, V) < \lambda_1(g, V)$ whenever $g > 0$ and $V_0 > 0$. -/
theorem swEigenvalues_strict_lt {g : ℝ} {V : Fin 2 → ℝ} (hg : 0 < g) (hh : 0 < V 0) :
    swEigenvalues g V 0 < swEigenvalues g V 1 := by
  rw [swEigenvalues_zero, swEigenvalues_one]
  linarith [waveSpeed_pos hg hh]

private abbrev proj2 (i : Fin 2) : (Fin 2 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i

private lemma hasFDerivAt_eq_of_apply {f : (Fin 2 → ℝ) → ℝ}
    {f' g' : (Fin 2 → ℝ) →L[ℝ] ℝ} {W : Fin 2 → ℝ}
    (hf : HasFDerivAt f f' W) (h : ∀ v, f' v = g' v) :
    HasFDerivAt f g' W :=
  (ContinuousLinearMap.ext h) ▸ hf

private lemma hasFDerivAt_pi2 {f : (Fin 2 → ℝ) → Fin 2 → ℝ}
    {M : Matrix (Fin 2) (Fin 2) ℝ} {W : Fin 2 → ℝ}
    {f0' f1' : (Fin 2 → ℝ) →L[ℝ] ℝ}
    (h0 : HasFDerivAt (fun w ↦ f w 0) f0' W) (h1 : HasFDerivAt (fun w ↦ f w 1) f1' W)
    (heq0 : ∀ v, f0' v = M 0 0 * v 0 + M 0 1 * v 1)
    (heq1 : ∀ v, f1' v = M 1 0 * v 0 + M 1 1 * v 1) :
    HasFDerivAt f (Matrix.toLin' M).toContinuousLinearMap W := by
  have hcomp : ∀ i : Fin 2, HasFDerivAt (fun w ↦ f w i)
      ((proj2 i).comp (Matrix.toLin' M).toContinuousLinearMap) W := fun i ↦ match i with
    | 0 => hasFDerivAt_eq_of_apply h0 fun v ↦ by
        simp [proj2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, heq0 v]
    | 1 => hasFDerivAt_eq_of_apply h1 fun v ↦ by
        simp [proj2, Matrix.mulVec, dotProduct, Fin.sum_univ_two, heq1 v]
  have hpi := hasFDerivAt_pi.mpr hcomp
  have hlin : ContinuousLinearMap.pi (fun i : Fin 2 ↦
      (proj2 i).comp (Matrix.toLin' M).toContinuousLinearMap) =
      (Matrix.toLin' M).toContinuousLinearMap := by ext v i; rfl
  rwa [hlin] at hpi

private lemma hasFDerivAt_div_zero {f : (Fin 2 → ℝ) → ℝ}
    {f' : (Fin 2 → ℝ) →L[ℝ] ℝ} {U : Fin 2 → ℝ}
    (hf : HasFDerivAt f f' U) (hU : U 0 ≠ 0) :
    HasFDerivAt (fun w ↦ f w / w 0) ((U 0)⁻¹ • f' + (-(f U / (U 0) ^ 2)) • proj2 0) U := by
  have hinv : HasFDerivAt (fun w : Fin 2 → ℝ ↦ (w 0)⁻¹)
      ((-(U 0 ^ 2)⁻¹) • proj2 0) U :=
    hasFDerivAt_eq_of_apply ((hasFDerivAt_inv hU).comp U ((proj2 0).hasFDerivAt (x := U)))
      fun v ↦ by simp [proj2]; ring
  rw [show (fun w ↦ f w / w 0) = fun w ↦ f w * (w 0)⁻¹ from
    funext fun _ ↦ div_eq_mul_inv _ _]
  exact hasFDerivAt_eq_of_apply (hf.mul hinv) fun v ↦ by simp [proj2, smul_eq_mul]; ring

/-- Exact Fréchet derivative of the conservative shallow-water flux $F_g$ at any state $U$ with
$U_0 \neq 0$: $dF_g(U) = A_g(\Psi(U))$. -/
theorem hasFDerivAt_swFlux (g : ℝ) {U : Fin 2 → ℝ} (hU : U 0 ≠ 0) :
    HasFDerivAt (swFlux g) (Matrix.toLin' (swFluxJacobian g (consToPrim U))).toContinuousLinearMap
      U := by
  have h0 := (proj2 0).hasFDerivAt (x := U)
  have h1 := (proj2 1).hasFDerivAt (x := U)
  have hdiv := hasFDerivAt_div_zero (h1.pow 2) hU
  have hgrav := (h0.pow 2).const_mul (g / 2)
  exact hasFDerivAt_pi2 h1 (hdiv.add hgrav)
    (fun v ↦ by simp [proj2])
    (fun v ↦ by simp only [add_apply, smul_apply, proj2, ContinuousLinearMap.proj_apply,
      smul_eq_mul, swFluxJacobian_one_zero, swFluxJacobian_one_one, consToPrim_zero,
      consToPrim_one]; field_simp [hU]; ring)

/-- Exact Fréchet derivative of `primToCons` at every primitive state $V \in \mathbb{R}^2$. -/
theorem hasFDerivAt_primToCons (V : Fin 2 → ℝ) :
    HasFDerivAt primToCons (Matrix.toLin' (primToConsJacobian V)).toContinuousLinearMap V := by
  have h0 := (proj2 0).hasFDerivAt (x := V)
  have h1 := (proj2 1).hasFDerivAt (x := V)
  exact hasFDerivAt_pi2 h0 (h0.mul h1)
    (fun v ↦ by simp [proj2])
    (fun v ↦ by simp [proj2]; ring)

/-- Exact Fréchet derivative of `consToPrim` at every conservative state $U$ with $U_0 \neq 0$. -/
theorem hasFDerivAt_consToPrim {U : Fin 2 → ℝ} (hU : U 0 ≠ 0) :
    HasFDerivAt consToPrim
      (Matrix.toLin' (consToPrimJacobian (consToPrim U))).toContinuousLinearMap U := by
  have h0 := (proj2 0).hasFDerivAt (x := U)
  have h1 := (proj2 1).hasFDerivAt (x := U)
  exact hasFDerivAt_pi2 h0 (hasFDerivAt_div_zero h1 hU)
    (fun v ↦ by simp [proj2])
    (fun v ↦ by simp only [add_apply, smul_apply, proj2, ContinuousLinearMap.proj_apply,
      smul_eq_mul, consToPrimJacobian_one_zero, consToPrimJacobian_one_one, consToPrim_zero,
      consToPrim_one]; field_simp [hU]; ring)

private lemma mat2_ext {A B : Matrix (Fin 2) (Fin 2) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Right-inverse identity $P(V) P^{-1}(V) = I_2$ whenever $V_0 \neq 0$. -/
theorem primToConsJacobian_mul_inv {V : Fin 2 → ℝ} (h : V 0 ≠ 0) :
    primToConsJacobian V * consToPrimJacobian V = 1 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h]
  ring

/-- Left-inverse identity $P^{-1}(V) P(V) = I_2$ whenever $V_0 \neq 0$. -/
theorem consToPrimJacobian_mul {V : Fin 2 → ℝ} (h : V 0 ≠ 0) :
    consToPrimJacobian V * primToConsJacobian V = 1 := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp [h]
  ring

/-- Division-free intertwining $A_g(V) P(V) = P(V) J_g(V)$ between the conservative flux Jacobian
and the primitive quasilinear Jacobian for every $V \in \mathbb{R}^2$. -/
theorem swFluxJacobian_mul_primToConsJacobian (g : ℝ) (V : Fin 2 → ℝ) :
    swFluxJacobian g V * primToConsJacobian V = primToConsJacobian V * swPrimJacobian g V := by
  refine mat2_ext ?_ ?_ ?_ ?_ <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Similarity relation $A_g(V) = P(V) J_g(V) P^{-1}(V)$ whenever $V_0 \neq 0$. -/
theorem swFluxJacobian_eq_conj (g : ℝ) {V : Fin 2 → ℝ} (h : V 0 ≠ 0) :
    swFluxJacobian g V = primToConsJacobian V * swPrimJacobian g V * consToPrimJacobian V := by
  rw [← swFluxJacobian_mul_primToConsJacobian, Matrix.mul_assoc, primToConsJacobian_mul_inv h,
    Matrix.mul_one]

/-- Inverse similarity relation $J_g(V) = P^{-1}(V) A_g(V) P(V)$ whenever $V_0 \neq 0$. -/
theorem swPrimJacobian_eq_conj (g : ℝ) {V : Fin 2 → ℝ} (h : V 0 ≠ 0) :
    swPrimJacobian g V = consToPrimJacobian V * swFluxJacobian g V * primToConsJacobian V := by
  rw [Matrix.mul_assoc, swFluxJacobian_mul_primToConsJacobian, ← Matrix.mul_assoc,
    consToPrimJacobian_mul h, Matrix.one_mul]

private lemma sqrt_ratio_identities {g h : ℝ} (hg : 0 < g) (hh : 0 < h) :
    Real.sqrt (h / g) * Real.sqrt (g / h) = 1 ∧
      g * Real.sqrt (h / g) = waveSpeed g h ∧
      waveSpeed g h * Real.sqrt (h / g) = h := by
  have hg_ne := ne_of_gt hg
  have hh_ne := ne_of_gt hh
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.sqrt_mul (div_nonneg (le_of_lt hh) (le_of_lt hg)),
      show h / g * (g / h) = 1 by field_simp [hg_ne, hh_ne], Real.sqrt_one]
  · rw [waveSpeed_def, ← Real.sqrt_sq (le_of_lt hg), ← Real.sqrt_mul (sq_nonneg g)]
    congr 1; rw [Real.sqrt_sq (le_of_lt hg)]; field_simp [hg_ne]
  · rw [waveSpeed_def, ← Real.sqrt_mul (mul_nonneg (le_of_lt hg) (le_of_lt hh)),
      show g * h * (h / g) = h ^ 2 by field_simp [hg_ne], Real.sqrt_sq (le_of_lt hh)]

/-- Right-inverse identity $\Upsilon_g(V) \Upsilon_g^{-1}(V) = I_2$ for $g > 0$ and $V_0 > 0$. -/
theorem swEigenvectors_mul_inv {g : ℝ} {V : Fin 2 → ℝ} (hg : 0 < g) (hh : 0 < V 0) :
    swEigenvectors g V * swEigenvectorsInv g V = 1 := by
  have hst := (sqrt_ratio_identities hg hh).1
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, one_ne_zero,
      swEigenvectors_zero_zero, swEigenvectors_zero_one, swEigenvectors_one_zero,
      swEigenvectors_one_one, swEigenvectorsInv_zero_zero, swEigenvectorsInv_zero_one,
      swEigenvectorsInv_one_zero, swEigenvectorsInv_one_one]
  · linear_combination hst
  · ring
  · ring
  · ring

/-- Left-inverse identity $\Upsilon_g^{-1}(V) \Upsilon_g(V) = I_2$ for $g > 0$ and $V_0 > 0$. -/
theorem swEigenvectorsInv_mul {g : ℝ} {V : Fin 2 → ℝ} (hg : 0 < g) (hh : 0 < V 0) :
    swEigenvectorsInv g V * swEigenvectors g V = 1 := by
  have hst := (sqrt_ratio_identities hg hh).1
  refine mat2_ext ?_ ?_ ?_ ?_ <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, Fin.isValue, zero_ne_one, not_false_eq_true, one_ne_zero,
      swEigenvectors_zero_zero, swEigenvectors_zero_one, swEigenvectors_one_zero,
      swEigenvectors_one_one, swEigenvectorsInv_zero_zero, swEigenvectorsInv_zero_one,
      swEigenvectorsInv_one_zero, swEigenvectorsInv_one_one]
  · linear_combination (1 / 2 : ℝ) * hst
  · linear_combination -(1 / 2 : ℝ) * hst
  · linear_combination -(1 / 2 : ℝ) * hst
  · linear_combination (1 / 2 : ℝ) * hst

/-- Right-eigenvector equation $J_g(V) r_k = \lambda_k(g, V) r_k$ for each column $k \in \{0, 1\}$
of `swEigenvectors g V` whenever $g > 0$ and $V_0 > 0$. -/
theorem swPrimJacobian_mulVec_swEigenvectors {g : ℝ} {V : Fin 2 → ℝ}
    (hg : 0 < g) (hh : 0 < V 0) (k : Fin 2) :
    swPrimJacobian g V *ᵥ (fun i ↦ swEigenvectors g V i k) =
      swEigenvalues g V k • (fun i ↦ swEigenvectors g V i k) := by
  rcases sqrt_ratio_identities hg hh with ⟨_, hgs, hcs⟩
  match k with
  | 0 =>
    refine vec2_ext ?_ ?_ <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        swPrimJacobian_zero_zero, swPrimJacobian_zero_one, swPrimJacobian_one_zero,
        swPrimJacobian_one_one, swEigenvectors_zero_zero, swEigenvectors_one_zero,
        swEigenvalues_zero]
    · linear_combination -hcs
    · linear_combination -hgs
  | 1 =>
    refine vec2_ext ?_ ?_ <;>
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
        swPrimJacobian_zero_zero, swPrimJacobian_zero_one, swPrimJacobian_one_zero,
        swPrimJacobian_one_one, swEigenvectors_zero_one, swEigenvectors_one_one,
        swEigenvalues_one]
    · linear_combination -hcs
    · linear_combination hgs

/-- Matrix eigenrelation $J_g(V) \Upsilon_g(V) = \Upsilon_g(V)\, \mathrm{diag}(\lambda(g, V))$
whenever $g > 0$ and $V_0 > 0$. -/
theorem swPrimJacobian_mul_swEigenvectors {g : ℝ} {V : Fin 2 → ℝ}
    (hg : 0 < g) (hh : 0 < V 0) :
    swPrimJacobian g V * swEigenvectors g V =
      swEigenvectors g V * Matrix.diagonal (swEigenvalues g V) := by
  ext i k
  have hk := congr_fun (swPrimJacobian_mulVec_swEigenvectors hg hh k) i
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.diagonal, mul_comm] using hk

/-- Exact diagonalization $J_g(V) = \Upsilon_g(V)\, \mathrm{diag}(\lambda(g, V))\,
\Upsilon_g^{-1}(V)$ of the primitive shallow-water Jacobian for $g > 0$ and $V_0 > 0$. -/
theorem swPrimJacobian_eq_diagonalization {g : ℝ} {V : Fin 2 → ℝ}
    (hg : 0 < g) (hh : 0 < V 0) :
    swPrimJacobian g V =
      swEigenvectors g V * Matrix.diagonal (swEigenvalues g V) * swEigenvectorsInv g V := by
  rw [← swPrimJacobian_mul_swEigenvectors hg hh, Matrix.mul_assoc, swEigenvectors_mul_inv hg hh,
    Matrix.mul_one]

/-- Exact diagonalization of the conservative shallow-water flux Jacobian $A_g(V)$ via
$P(V) \Upsilon_g(V)$ for $g > 0$ and $V_0 > 0$. -/
theorem swFluxJacobian_eq_diagonalization {g : ℝ} {V : Fin 2 → ℝ}
    (hg : 0 < g) (hh : 0 < V 0) :
    swFluxJacobian g V =
      (primToConsJacobian V * swEigenvectors g V) * Matrix.diagonal (swEigenvalues g V) *
        (swEigenvectorsInv g V * consToPrimJacobian V) := by
  rw [swFluxJacobian_eq_conj g (ne_of_gt hh), swPrimJacobian_eq_diagonalization hg hh]
  simp only [Matrix.mul_assoc]

/-- Linear independence of the two columns of `swEigenvectors g V` when $g > 0$ and $V_0 > 0$. -/
theorem linearIndependent_swEigenvectors {g : ℝ} {V : Fin 2 → ℝ} (hg : 0 < g) (hh : 0 < V 0) :
    LinearIndependent ℝ (fun k i ↦ swEigenvectors g V i k) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha
  have hmul : swEigenvectors g V *ᵥ a = 0 := by
    ext i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
      using congr_fun ha i
  have ha0 : a = (swEigenvectorsInv g V * swEigenvectors g V) *ᵥ a := by
    rw [swEigenvectorsInv_mul hg hh, Matrix.one_mulVec]
  rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero] at ha0
  exact fun k ↦ congr_fun ha0 k

/-- Subcritical Froude regime characterization: for $g > 0$ and $V_0 > 0$,
$\mathrm{Fr}_g(V) < 1$ iff the eigenvalues satisfy $\lambda_0 < 0 < \lambda_1$. -/
theorem froudeNumber_lt_one_iff {g : ℝ} {V : Fin 2 → ℝ} (hg : 0 < g) (hh : 0 < V 0) :
    froudeNumber g V < 1 ↔ swEigenvalues g V 0 < 0 ∧ 0 < swEigenvalues g V 1 := by
  have hc := waveSpeed_pos hg hh
  rw [froudeNumber_def, div_lt_one hc, abs_lt, swEigenvalues_zero, swEigenvalues_one]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- Supercritical Froude regime characterization: for $g > 0$ and $V_0 > 0$,
$1 < \mathrm{Fr}_g(V)$ iff both eigenvalues have the same strict sign. -/
theorem one_lt_froudeNumber_iff {g : ℝ} {V : Fin 2 → ℝ} (hg : 0 < g) (hh : 0 < V 0) :
    1 < froudeNumber g V ↔
      (0 < swEigenvalues g V 0 ∧ 0 < swEigenvalues g V 1) ∨
        (swEigenvalues g V 0 < 0 ∧ swEigenvalues g V 1 < 0) := by
  have hc := waveSpeed_pos hg hh
  rw [froudeNumber_def, one_lt_div hc, lt_abs, swEigenvalues_zero, swEigenvalues_one]
  constructor
  · rintro (hpos | hneg)
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- Critical Froude regime characterization: for $g > 0$ and $V_0 > 0$,
$\mathrm{Fr}_g(V) = 1$ iff one of the two characteristic speeds vanishes. -/
theorem froudeNumber_eq_one_iff {g : ℝ} {V : Fin 2 → ℝ} (hg : 0 < g) (hh : 0 < V 0) :
    froudeNumber g V = 1 ↔ swEigenvalues g V 0 = 0 ∨ swEigenvalues g V 1 = 0 := by
  have hc := waveSpeed_pos hg hh
  rw [froudeNumber_def, div_eq_one_iff_eq (ne_of_gt hc), abs_eq (le_of_lt hc),
    swEigenvalues_zero, swEigenvalues_one]
  constructor
  · rintro (hpos | hneg)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rintro (h0 | h1)
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

private lemma hasDerivAt_matrix_of_entries {m n : Type*} [Finite m] [Finite n]
    {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {μ₀ : ℝ}
    (h : ∀ i j, HasDerivAt (fun μ ↦ A μ i j) (A' i j) μ₀) :
    HasDerivAt A A' μ₀ := by
  open scoped Matrix.Norms.Operator in
  cases nonempty_fintype m
  cases nonempty_fintype n
  let ofCLM : (m → n → ℝ) →L[ℝ] Matrix m n ℝ :=
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := continuous_id }
  have hpi : HasDerivAt (fun μ i j ↦ A μ i j) (fun i j ↦ A' i j) μ₀ :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j
  exact ofCLM.hasFDerivAt.comp_hasDerivAt μ₀ hpi

/-- Determinant of `swFluxJacobian g ![h, u]`:
`(swFluxJacobian g ![h, u]).det = u ^ 2 - g * h`. -/
theorem det_swFluxJacobian (g h u : ℝ) :
    (swFluxJacobian g ![h, u]).det = u ^ 2 - g * h := by
  rw [Matrix.det_fin_two]
  simp only [swFluxJacobian_zero_zero, swFluxJacobian_one_one, swFluxJacobian_zero_one,
    swFluxJacobian_one_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- Trace of `swFluxJacobian g ![h, u]`:
`(swFluxJacobian g ![h, u]).trace = 2 * u`. -/
theorem trace_swFluxJacobian (g h u : ℝ) :
    (swFluxJacobian g ![h, u]).trace = 2 * u := by
  rw [Matrix.trace_fin_two]
  simp only [swFluxJacobian_zero_zero, swFluxJacobian_one_one, Matrix.cons_val_one,
    Matrix.cons_val_zero, zero_add]

/-- Derivative of `s ↦ swFluxJacobian g ![h s, u s]` along differentiable
scalar curves `h, u : ℝ → ℝ`. -/
theorem hasDerivAt_swFluxJacobian (g : ℝ) {h u : ℝ → ℝ} {h' u' t : ℝ}
    (hh : HasDerivAt h h' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ swFluxJacobian g ![h s, u s])
      (Matrix.of ![![0, 0], ![g * h' - 2 * u t * u', 2 * u']]) t := by
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · simpa [swFluxJacobian_def] using hasDerivAt_const t (0 : ℝ)
  · simpa [swFluxJacobian_def] using hasDerivAt_const t (1 : ℝ)
  · have hsq : HasDerivAt (fun s ↦ u s ^ 2) (2 * u t * u') t := by
      have hp := hu.pow 2
      refine hp.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    simpa [swFluxJacobian_def] using (hh.const_mul g).fun_sub hsq
  · simpa [swFluxJacobian_def] using hu.const_mul 2

end Hyperbolicity

/-! ### 4. Equivalence of conservative, primitive, and equilibrium PDE forms & steady states -/

section PDEEquivalence

private lemma deriv_mul_eq {f k : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hk : DifferentiableAt ℝ k x) :
    deriv (fun y ↦ f y * k y) x = deriv f x * k x + f x * deriv k x :=
  (hf.hasDerivAt.mul hk.hasDerivAt).deriv

private lemma deriv_momentum_flux {h u : ℝ → ℝ} (g : ℝ) {x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hu : DifferentiableAt ℝ u x) :
    deriv (fun y ↦ h y * u y ^ 2 + g / 2 * h y ^ 2) x =
      deriv h x * u x ^ 2 + 2 * h x * u x * deriv u x + g * h x * deriv h x := by
  have hd : HasDerivAt (fun y ↦ h y * u y ^ 2 + g / 2 * h y ^ 2)
      (deriv h x * u x ^ 2 + h x * ((2 : ℕ) * u x ^ 1 * deriv u x) +
        g / 2 * ((2 : ℕ) * h x ^ 1 * deriv h x)) x :=
    (hh.hasDerivAt.mul (hu.hasDerivAt.pow 2)).add ((hh.hasDerivAt.pow 2).const_mul (g / 2))
  rw [hd.deriv]; push_cast; ring

private lemma deriv_total_head {h u Z Q : ℝ → ℝ} (g : ℝ) {x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hu : DifferentiableAt ℝ u x)
    (hZ : DifferentiableAt ℝ Z x) (hQ : DifferentiableAt ℝ Q x) :
    deriv (fun y ↦ u y ^ 2 / 2 + g * (h y + Z y) + Q y) x =
      u x * deriv u x + g * (deriv h x + deriv Z x) + deriv Q x := by
  have hd : HasDerivAt (fun y ↦ u y ^ 2 / 2 + g * (h y + Z y) + Q y)
      (((2 : ℕ) * u x ^ 1 * deriv u x) / 2 + g * (deriv h x + deriv Z x) + deriv Q x) x :=
    (((hu.hasDerivAt.pow 2).div_const 2).add
      ((hh.hasDerivAt.add hZ.hasDerivAt).const_mul g)).add hQ.hasDerivAt
  rw [hd.deriv]; push_cast; ring

/-- Conservative versus primitive mass-continuity chain-rule identity:
$\partial_t h + \partial_x(h u) = \partial_t h + h\,\partial_x u + u\,\partial_x h$. -/
theorem mass_continuity_eq_prim {h u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hh_x : DifferentiableAt ℝ (h t) x) (hu_x : DifferentiableAt ℝ (u t) x) :
    deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * u t y) x =
      deriv (fun s ↦ h s x) t + h t x * deriv (u t) x + u t x * deriv (h t) x := by
  rw [deriv_mul_eq hh_x hu_x]; ring

/-- Pointwise convective-flux Leibniz identity:
$\partial_t(h u) + \partial_x(h u^2 + \frac{g}{2} h^2) = u(\partial_t h + \partial_x(h u)) +
h(\partial_t u + u\,\partial_x u + g\,\partial_x h)$. -/
theorem momentum_flux_div_decomp {h u : ℝ → ℝ → ℝ} (g : ℝ) {t x : ℝ}
    (hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hh_x : DifferentiableAt ℝ (h t) x) (hu_x : DifferentiableAt ℝ (u t) x) :
    deriv (fun s ↦ h s x * u s x) t + deriv (fun y ↦ h t y * u t y ^ 2 + g / 2 * h t y ^ 2) x =
      u t x * (deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * u t y) x) +
        h t x * (deriv (fun s ↦ u s x) t + u t x * deriv (u t) x + g * deriv (h t) x) := by
  rw [deriv_mul_eq hh_t hu_t, deriv_momentum_flux g hh_x hu_x, deriv_mul_eq hh_x hu_x]; ring

/-- Conservative versus equilibrium momentum balance: when $h(t, x) > 0$, mass continuity
$\partial_t h + \partial_x(h u) = 0$ holds at $(t, x)$, and
$Q'(x) = (g n^2 / h^{10/3}) |h u|(h u)$, the conservative momentum residual equals
$h \bigl(\partial_t u + \partial_x(\frac{1}{2} u^2 + g(h + Z) + Q)\bigr)$. -/
theorem momentum_balance_eq_equilibrium
    {h u : ℝ → ℝ → ℝ} {Z Q : ℝ → ℝ} {g n t x : ℝ}
    (hh_pos : 0 < h t x)
    (hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hh_x : DifferentiableAt ℝ (h t) x) (hu_x : DifferentiableAt ℝ (u t) x)
    (hZ_x : DifferentiableAt ℝ Z x) (hQ_x : DifferentiableAt ℝ Q x)
    (hmass : deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * u t y) x = 0)
    (hQ_deriv : deriv Q x =
      g * n ^ 2 / h t x ^ ((10 : ℝ) / 3) * |h t x * u t x| * (h t x * u t x)) :
    deriv (fun s ↦ h s x * u s x) t +
        deriv (fun y ↦ h t y * u t y ^ 2 + g / 2 * h t y ^ 2) x +
        g * h t x * deriv Z x +
        g * n ^ 2 / h t x ^ ((7 : ℝ) / 3) * |h t x * u t x| * (h t x * u t x) =
      h t x * (deriv (fun s ↦ u s x) t +
        deriv (fun y ↦ u t y ^ 2 / 2 + g * (h t y + Z y) + Q y) x) := by
  have hman := swManningSource_eq_neg_mul_ten_thirds
    (g := g) (n := n) (q := h t x * u t x) hh_pos
  rw [swManningSource_def] at hman
  rw [momentum_flux_div_decomp g hh_t hu_t hh_x hu_x, hmass,
    deriv_total_head g hh_x hu_x hZ_x hQ_x, hQ_deriv]
  linear_combination -hman

/-- Conservative versus primitive momentum balance: when $h(t, x) > 0$, mass continuity
$\partial_t h + \partial_x(h u) = 0$ holds at $(t, x)$, and
$Q'(x) = (g n^2 / h^{10/3}) |h u|(h u)$, both the conservative momentum residual and
$h(\partial_t u + \partial_x E)$ equal
$h \bigl(\partial_t u + u\,\partial_x u + g(\partial_x h + Z') +
(g n^2 / h^{4/3}) |u| u\bigr)$. -/
theorem momentum_balance_eq_prim {h u : ℝ → ℝ → ℝ} {Z Q : ℝ → ℝ} {g n t x : ℝ}
    (hh_pos : 0 < h t x)
    (hh_t : DifferentiableAt ℝ (fun s ↦ h s x) t)
    (hu_t : DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hh_x : DifferentiableAt ℝ (h t) x) (hu_x : DifferentiableAt ℝ (u t) x)
    (hZ_x : DifferentiableAt ℝ Z x) (hQ_x : DifferentiableAt ℝ Q x)
    (hmass : deriv (fun s ↦ h s x) t + deriv (fun y ↦ h t y * u t y) x = 0)
    (hQ_deriv : deriv Q x =
      g * n ^ 2 / h t x ^ ((10 : ℝ) / 3) * |h t x * u t x| * (h t x * u t x)) :
    h t x * (deriv (fun s ↦ u s x) t +
        deriv (fun y ↦ u t y ^ 2 / 2 + g * (h t y + Z y) + Q y) x) =
      h t x * (deriv (fun s ↦ u s x) t + u t x * deriv (u t) x +
        g * (deriv (h t) x + deriv Z x) +
        g * n ^ 2 / h t x ^ ((4 : ℝ) / 3) * |u t x| * u t x) ∧
    deriv (fun s ↦ h s x * u s x) t +
        deriv (fun y ↦ h t y * u t y ^ 2 + g / 2 * h t y ^ 2) x +
        g * h t x * deriv Z x +
        g * n ^ 2 / h t x ^ ((7 : ℝ) / 3) * |h t x * u t x| * (h t x * u t x) =
      h t x * (deriv (fun s ↦ u s x) t + u t x * deriv (u t) x +
        g * (deriv (h t) x + deriv Z x) +
        g * n ^ 2 / h t x ^ ((4 : ℝ) / 3) * |u t x| * u t x) := by
  have heq : h t x * (deriv (fun s ↦ u s x) t +
      deriv (fun y ↦ u t y ^ 2 / 2 + g * (h t y + Z y) + Q y) x) =
      h t x * (deriv (fun s ↦ u s x) t + u t x * deriv (u t) x +
        g * (deriv (h t) x + deriv Z x) +
        g * n ^ 2 / h t x ^ ((4 : ℝ) / 3) * |u t x| * u t x) := by
    rw [deriv_total_head g hh_x hu_x hZ_x hQ_x, hQ_deriv, manning_slope_eq_prim hh_pos rfl]
    ring
  exact ⟨heq, (momentum_balance_eq_equilibrium hh_pos hh_t hu_t hh_x hu_x hZ_x hQ_x
    hmass hQ_deriv).trans heq⟩

/-- Pointwise steady source-flux decomposition:
$(h u^2 + \frac{g}{2} h^2)' - u (h u)' - h E' = -g h Z' - h Q'$. -/
theorem steady_source_decomp {h u Z Q : ℝ → ℝ} (g : ℝ) {x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hu : DifferentiableAt ℝ u x)
    (hZ : DifferentiableAt ℝ Z x) (hQ : DifferentiableAt ℝ Q x) :
    deriv (fun y ↦ h y * u y ^ 2 + g / 2 * h y ^ 2) x -
        u x * deriv (fun y ↦ h y * u y) x -
        h x * deriv (fun y ↦ u y ^ 2 / 2 + g * (h y + Z y) + Q y) x =
      -g * h x * deriv Z x - h x * deriv Q x := by
  rw [deriv_momentum_flux g hh hu, deriv_mul_eq hh hu, deriv_total_head g hh hu hZ hQ]; ring

/-- Smooth steady-state implication: whenever $(h u)'(x) = 0$ and
$(\frac{1}{2} u^2 + g(h + Z) + Q)'(x) = 0$, the conservative steady momentum balance
$(h u^2 + \frac{g}{2} h^2)'(x) = -g h(x) Z'(x) - h(x) Q'(x)$ holds identically. -/
theorem steady_momentum_balance_of_equilibrium {h u Z Q : ℝ → ℝ} {g x : ℝ}
    (hh : DifferentiableAt ℝ h x) (hu : DifferentiableAt ℝ u x)
    (hZ : DifferentiableAt ℝ Z x) (hQ : DifferentiableAt ℝ Q x)
    (hq : deriv (fun y ↦ h y * u y) x = 0)
    (hE : deriv (fun y ↦ u y ^ 2 / 2 + g * (h y + Z y) + Q y) x = 0) :
    deriv (fun y ↦ h y * u y ^ 2 + g / 2 * h y ^ 2) x =
      -g * h x * deriv Z x - h x * deriv Q x := by
  have h := steady_source_decomp g hh hu hZ hQ
  rw [hq, hE] at h
  linarith

/-- Smooth Manning steady-state implication: for $h(x) > 0$, $(h u)'(x) = 0$, $E'(x) = 0$, and
$Q'(x) = (g n^2 / h^{10/3}) |h u|(h u)$, the conservative steady balance with Manning friction
$(h u^2 + \frac{g}{2} h^2)'(x) = -g h(x) Z'(x) + S_{\mathrm{Man}}(g, n, h(x) u(x), h(x))$
holds. -/
theorem steady_manning_balance_of_equilibrium {h u Z Q : ℝ → ℝ} {g n x : ℝ}
    (hh_pos : 0 < h x) (hh : DifferentiableAt ℝ h x) (hu : DifferentiableAt ℝ u x)
    (hZ : DifferentiableAt ℝ Z x) (hQ : DifferentiableAt ℝ Q x)
    (hq : deriv (fun y ↦ h y * u y) x = 0)
    (hE : deriv (fun y ↦ u y ^ 2 / 2 + g * (h y + Z y) + Q y) x = 0)
    (hQ_deriv : deriv Q x = g * n ^ 2 / h x ^ ((10 : ℝ) / 3) * |h x * u x| * (h x * u x)) :
    deriv (fun y ↦ h y * u y ^ 2 + g / 2 * h y ^ 2) x =
      -g * h x * deriv Z x + swManningSource g n (h x * u x) (h x) := by
  rw [steady_momentum_balance_of_equilibrium hh hu hZ hQ hq hE, hQ_deriv,
    swManningSource_eq_neg_mul_ten_thirds hh_pos]
  ring

/-- Two-way smooth steady-state equivalence: when $h(x) > 0$ and $(h u)'(x) = 0$, the conservative
steady momentum balance holds at $x$ if and only if $E'(x) = 0$. -/
theorem steady_momentum_balance_iff_equilibrium {h u Z Q : ℝ → ℝ} {g x : ℝ}
    (hh_pos : 0 < h x) (hh : DifferentiableAt ℝ h x) (hu : DifferentiableAt ℝ u x)
    (hZ : DifferentiableAt ℝ Z x) (hQ : DifferentiableAt ℝ Q x)
    (hq : deriv (fun y ↦ h y * u y) x = 0) :
    deriv (fun y ↦ h y * u y ^ 2 + g / 2 * h y ^ 2) x =
        -g * h x * deriv Z x - h x * deriv Q x ↔
      deriv (fun y ↦ u y ^ 2 / 2 + g * (h y + Z y) + Q y) x = 0 := by
  have hdec := steady_source_decomp g hh hu hZ hQ
  rw [hq, mul_zero, sub_zero] at hdec
  constructor
  · intro hbal
    have hmul : h x * deriv (fun y ↦ u y ^ 2 / 2 + g * (h y + Z y) + Q y) x = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left (ne_of_gt hh_pos)
  · intro hE
    rw [hE, mul_zero, sub_zero] at hdec
    exact hdec

/-- Still-water (lake-at-rest) reduction: when $u = 0$ and $h + Z = \widehat{w}$, the zero-potential
equilibrium variable vector reduces to the constant $(0, g \widehat{w})$. -/
theorem equilibriumVars_still_water (g : ℝ) {h u Z wHat : ℝ} (hu : u = 0) (hw : h + Z = wHat) :
    equilibriumVars g Z 0 ![h, u] = ![0, g * wHat] := by
  ext i; fin_cases i <;> simp [equilibriumTotalHead_def, hu, hw]

/-- Frictionless cubic depth-energy characterization: for $g \neq 0$, $h \neq 0$, and $q = h u$,
$\frac{1}{2} u^2 + g(h + Z) = E$ iff $h^3 + \frac{g Z - E}{g} h^2 + \frac{q^2}{2 g} = 0$. -/
theorem cubic_depth_energy_iff {g h u Z E q : ℝ} (hg : g ≠ 0) (hh : h ≠ 0) (hq : q = h * u) :
    u ^ 2 / 2 + g * (h + Z) = E ↔ h ^ 3 + (g * Z - E) / g * h ^ 2 + q ^ 2 / (2 * g) = 0 := by
  have hfac : h ^ 3 + (g * Z - E) / g * h ^ 2 + q ^ 2 / (2 * g) =
      h ^ 2 / g * (u ^ 2 / 2 + g * (h + Z) - E) := by
    rw [hq]; field_simp [hg]; ring
  rw [hfac, mul_eq_zero, div_eq_zero_iff]
  have hh2 : ¬(h ^ 2 = 0 ∨ g = 0) := by
    rintro (h0 | hg0)
    · exact hh (sq_eq_zero_iff.mp h0)
    · exact hg hg0
  exact ⟨fun hE ↦ Or.inr (sub_eq_zero.mpr hE),
    fun hdisj ↦ sub_eq_zero.mp (hdisj.resolve_left hh2)⟩

end PDEEquivalence

/-! ### 5. Concrete subcritical, supercritical, equilibrium, and degeneracy witnesses -/

section Witnesses

/-- Active subcritical hyperbolic witness: at $g = 9.812$ and $V = (2, 1)$, the flow is strictly
subcritical ($\mathrm{Fr} < 1$, $\lambda_0 < 0 < \lambda_1$), `swEigenvectors` is linearly
independent, and `swPrimJacobian` diagonalizes explicitly. -/
private theorem subcritical_hyperbolic_witness :
    let g : ℝ := 9.812
    let V : Fin 2 → ℝ := ![2, 1]
    froudeNumber g V < 1 ∧
      swEigenvalues g V 0 < 0 ∧ 0 < swEigenvalues g V 1 ∧
      LinearIndependent ℝ (fun k i ↦ swEigenvectors g V i k) ∧
      swPrimJacobian g V =
        swEigenvectors g V * Matrix.diagonal (swEigenvalues g V) * swEigenvectorsInv g V := by
  have hg : (0 : ℝ) < 9.812 := by norm_num
  have hh : (0 : ℝ) < (![2, 1] : Fin 2 → ℝ) 0 := by norm_num
  have hc : 1 < waveSpeed 9.812 2 := by
    rw [waveSpeed_def, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfr : froudeNumber 9.812 ![2, 1] < 1 := by
    rw [froudeNumber_def, div_lt_one (waveSpeed_pos hg hh)]
    simpa using hc
  rcases (froudeNumber_lt_one_iff hg hh).mp hfr with ⟨hev0, hev1⟩
  exact ⟨hfr, hev0, hev1, linearIndependent_swEigenvectors hg hh,
    swPrimJacobian_eq_diagonalization hg hh⟩

/-- Active supercritical hyperbolic witness: at $g = 9.812$ and $V = (2, 12)$, the flow is strictly
supercritical ($1 < \mathrm{Fr}$, $0 < \lambda_0 < \lambda_1$), `swEigenvectors` is linearly
independent, and `swPrimJacobian` diagonalizes explicitly. -/
private theorem supercritical_hyperbolic_witness :
    let g : ℝ := 9.812
    let V : Fin 2 → ℝ := ![2, 12]
    1 < froudeNumber g V ∧
      0 < swEigenvalues g V 0 ∧ 0 < swEigenvalues g V 1 ∧
      LinearIndependent ℝ (fun k i ↦ swEigenvectors g V i k) ∧
      swPrimJacobian g V =
        swEigenvectors g V * Matrix.diagonal (swEigenvalues g V) * swEigenvectorsInv g V := by
  have hg : (0 : ℝ) < 9.812 := by norm_num
  have hh : (0 : ℝ) < (![2, 12] : Fin 2 → ℝ) 0 := by norm_num
  have hc : waveSpeed 9.812 2 < 12 := by
    rw [waveSpeed_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hfr : 1 < froudeNumber 9.812 ![2, 12] := by
    rw [froudeNumber_def, one_lt_div (waveSpeed_pos hg hh)]
    simpa using hc
  have hev0 : 0 < swEigenvalues 9.812 ![2, 12] 0 := by
    simp only [swEigenvalues_zero, cons_val_one, cons_val_zero]; linarith
  have hev1 : 0 < swEigenvalues 9.812 ![2, 12] 1 :=
    lt_trans hev0 (swEigenvalues_strict_lt hg hh)
  exact ⟨hfr, hev0, hev1, linearIndependent_swEigenvectors hg hh,
    swPrimJacobian_eq_diagonalization hg hh⟩

/-- Active lake-at-rest equilibrium witness over variable bathymetry $Z(x) = \cos x$ with
$h(x) = 4 - \cos x > 0$ and $u(x) = 0$: equilibrium variables equal $(0, 4 g)$ and the conservative
Manning steady balance holds for all $g, n, x \in \mathbb{R}$. -/
private theorem lake_at_rest_cos_witness (g n x : ℝ) :
    let h := fun y : ℝ ↦ 4 - Real.cos y
    let u := fun _ : ℝ ↦ (0 : ℝ)
    let Z := Real.cos
    0 < h x ∧ Z 0 ≠ Z Real.pi ∧
      equilibriumVars g (Z x) 0 ![h x, u x] = ![0, 4 * g] ∧
      deriv (fun y ↦ h y * u y ^ 2 + g / 2 * h y ^ 2) x =
        -g * h x * deriv Z x + swManningSource g n (h x * u x) (h x) := by
  have hh_pos : 0 < 4 - Real.cos x := by linarith [Real.cos_le_one x]
  have hZ_ne : Real.cos 0 ≠ Real.cos Real.pi := by
    rw [Real.cos_zero, Real.cos_pi]; norm_num
  have heq : equilibriumVars g (Real.cos x) 0 ![4 - Real.cos x, 0] = ![0, 4 * g] := by
    rw [equilibriumVars_still_water g rfl (sub_add_cancel 4 (Real.cos x))]; ring_nf
  have hbal :
      deriv (fun y : ℝ ↦ (4 - Real.cos y) * (0 : ℝ) ^ 2 + g / 2 * (4 - Real.cos y) ^ 2) x =
        -g * (4 - Real.cos x) * deriv Real.cos x +
          swManningSource g n ((4 - Real.cos x) * 0) (4 - Real.cos x) :=
    steady_manning_balance_of_equilibrium (Q := fun _ ↦ 0) hh_pos
      ((differentiableAt_const 4).sub Real.differentiableAt_cos)
      (differentiableAt_const 0) Real.differentiableAt_cos (differentiableAt_const 0)
      (by simp)
      (by
        have hcon : (fun y : ℝ ↦ (0 : ℝ) ^ 2 / 2 + g * (4 - Real.cos y + Real.cos y) + 0) =
            fun _ ↦ 4 * g := funext fun y ↦ by ring
        rw [hcon, deriv_const])
      (by simp)
  exact ⟨hh_pos, hZ_ne, heq, hbal⟩

/-- Active smooth moving-water equilibrium witness ($g = 1, n = 0$) over non-flat bathymetry
$Z(x) = 30 - e^{-2 x} - \frac{1}{2} e^{4 x}$ with $h(x) = e^{-2 x}$ and $u(x) = e^{2 x}$. -/
private theorem moving_water_exp_witness (x : ℝ) :
    let h := fun y : ℝ ↦ Real.exp (-2 * y)
    let u := fun y : ℝ ↦ Real.exp (2 * y)
    let Z := fun y : ℝ ↦ 30 - Real.exp (-2 * y) - 1 / 2 * Real.exp (4 * y)
    0 < h x ∧ u x ≠ 0 ∧
      equilibriumVars 1 (Z x) 0 ![h x, u x] = ![1, 30] ∧
      deriv (fun y ↦ h y * u y ^ 2 + (1 : ℝ) / 2 * h y ^ 2) x = -1 * h x * deriv Z x := by
  have hh_pos : 0 < Real.exp (-2 * x) := Real.exp_pos _
  have hu_ne : Real.exp (2 * x) ≠ 0 := ne_of_gt (Real.exp_pos _)
  have hmul : ∀ y : ℝ, Real.exp (-2 * y) * Real.exp (2 * y) = 1 := fun y ↦ by
    rw [← Real.exp_add]; simp
  have hsq : ∀ y : ℝ, Real.exp (2 * y) ^ 2 = Real.exp (4 * y) := fun y ↦ by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have heq : equilibriumVars 1 (30 - Real.exp (-2 * x) - 1 / 2 * Real.exp (4 * x)) 0
      ![Real.exp (-2 * x), Real.exp (2 * x)] = ![1, 30] := by
    refine vec2_ext (by simpa using hmul x) ?_
    simp only [equilibriumVars_one, equilibriumTotalHead_def, cons_val_zero, cons_val_one, hsq]
    ring
  have hh_d : DifferentiableAt ℝ (fun y ↦ Real.exp (-2 * y)) x :=
    ((differentiableAt_id.const_mul (-2)).exp)
  have hu_d : DifferentiableAt ℝ (fun y ↦ Real.exp (2 * y)) x :=
    ((differentiableAt_id.const_mul 2).exp)
  have hZ_d : DifferentiableAt ℝ
      (fun y ↦ 30 - Real.exp (-2 * y) - 1 / 2 * Real.exp (4 * y)) x :=
    ((differentiableAt_const 30).sub hh_d).sub
      (((differentiableAt_id.const_mul 4).exp).const_mul (1 / 2))
  have hbal := steady_momentum_balance_of_equilibrium (Q := fun _ ↦ 0) (g := 1)
    hh_d hu_d hZ_d (differentiableAt_const 0)
    (by simp_rw [hmul]; exact deriv_const x 1)
    (by
      have hE : (fun y : ℝ ↦ Real.exp (2 * y) ^ 2 / 2 +
          1 * (Real.exp (-2 * y) + (30 - Real.exp (-2 * y) - 1 / 2 * Real.exp (4 * y))) + 0) =
          fun _ ↦ 30 := funext fun y ↦ by rw [hsq]; ring
      rw [hE, deriv_const])
  rw [deriv_const, mul_zero, sub_zero] at hbal
  exact ⟨hh_pos, hu_ne, heq, hbal⟩

/-- Negative dry-bed degeneracy witness at $V_{\mathrm{dry}} = (0, 1)$: wave speed vanishes,
characteristic speeds coalesce, the columns of `swEigenvectors` are linearly dependent, and
`consToPrim (primToCons ![0, 1]) ≠ ![0, 1]`. -/
private theorem dry_bed_degeneracy_witness (g : ℝ) :
    let V : Fin 2 → ℝ := ![0, 1]
    waveSpeed g (V 0) = 0 ∧
      swEigenvalues g V 0 = swEigenvalues g V 1 ∧
      ¬ LinearIndependent ℝ (fun k i ↦ swEigenvectors g V i k) ∧
      consToPrim (primToCons V) ≠ V := by
  refine ⟨by simp, by simp, ?_, ?_⟩
  · intro hli
    rw [Fintype.linearIndependent_iff] at hli
    have hzero :
        ∑ k : Fin 2, (![1, -1] : Fin 2 → ℝ) k • (fun i ↦ swEigenvectors g ![0, 1] i k) =
          0 := by ext i; fin_cases i <;> simp [Fin.sum_univ_two]
    have h0 := hli ![1, -1] hzero 0
    norm_num at h0
  · intro heq
    have h1 := congr_fun heq 1
    simp at h1

/-- Non-tautology steady-balance witness: a flat-depth profile $h(x) = 2$, $u(x) = 0$ over sloping
bathymetry $Z(x) = x$ fails the frictionless steady momentum balance whenever $g \neq 0$. -/
theorem not_steady_balance_sloping_flat_depth {g : ℝ} (hg : g ≠ 0) (x : ℝ) :
    deriv (fun _ : ℝ ↦ swFlux g (primToCons ![2, 0]) 1) x ≠
      swTopographySource g (deriv (fun y : ℝ ↦ y) x) 2 1 := by
  rw [deriv_const, deriv_id'', swTopographySource_one]
  intro h
  exact hg (by linarith)

end Witnesses

end PaperLib.PDE.ShallowWater
