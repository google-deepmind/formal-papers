/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.FiniteVolume.RiemannSolver
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Path-Conservative Central-Upwind Schemes, Exact Nonconservative Quadrature, and Invariance

This module develops finite-volume and time-integration theory for multidimensional
path-conservative central-upwind (PCCU) schemes on real vector spaces (`[AddCommGroup E]
[Module ℝ E]`, `[NormedAddCommGroup E] [NormedSpace ℝ E]`), `ℝ`, and `Fin n → ℝ`. All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `NumericalAnalysis.FiniteVolume.reconEast`, `NumericalAnalysis.FiniteVolume.reconWest`,
  `NumericalAnalysis.FiniteVolume.reconNorth`, `NumericalAnalysis.FiniteVolume.reconSouth`:
  East, West, North, and South cell-interface reconstructions from cell-center states and slopes.
* `NumericalAnalysis.FiniteVolume.linearCellRecon1D`,
  `NumericalAnalysis.FiniteVolume.linearCellRecon2D`, `NumericalAnalysis.FiniteVolume.linearPath`:
  1D/2D affine cell reconstructions and unit-interval linear segment path.
* `NumericalAnalysis.FiniteVolume.affineRatioCellQuad`,
  `NumericalAnalysis.FiniteVolume.affineRatioPathQuad`:
  exact logarithmic quadrature formulas for ratios of affine cell reconstructions and linear paths.
* `NumericalAnalysis.FiniteVolume.pccuDirBalance`, `NumericalAnalysis.FiniteVolume.pccuRHS2D`:
  directional and 2D semi-discrete path-conservative central-upwind balance operators.
* `NumericalAnalysis.FiniteVolume.shuOsherRK3Step`:
  optimal 3-stage, 3rd-order SSP Shu–Osher Runge–Kutta time-step operator.

## Main results

* **Affine reconstruction & path derivatives**: midpoint/jump identities, uniform-grid edge
  identities, `ℝ`-linear map equivariance, and exact derivatives `hasDerivAt_linearCellRecon1D`,
  `hasDerivAt_linearPath`.
* **Exact polynomial and logarithmic nonconservative quadrature**:
  `intervalIntegral_linearCellRecon1D`, `intervalIntegral_mul_linearCellRecon1D`,
  `intervalIntegral_dot_linearCellRecon1D` (with uniform-grid `_cell` wrappers),
  `intervalIntegral_linearPath`, `intervalIntegral_mul_linearPath`,
  `intervalIntegral_dot_linearPath`, exact ratio quadratures
  `intervalIntegral_div_linearCellRecon1D` and `intervalIntegral_div_linearPath`, and
  removable-singularity continuity `tendsto_affineRatioCellQuad_zero`,
  `tendsto_affineRatioPathQuad_self`.
* **Central-upwind flux bridge & PCCU linear invariance**: `map_hllStarFlux`,
  `map_hllStarFlux_eq_zero`, the sharp wave-speed-enclosed advection bound
  `abs_hllStarFlux_advection_le`, well-balanced vanishing (`pccuDirBalance_eq_zero`,
  `pccuRHS2D_eq_zero`), and `ℝ`-linear map equivariance (`map_pccuDirBalance`, `map_pccuRHS2D`,
  `map_pccuDirBalance_eq_zero`, `map_pccuRHS2D_eq_zero`).
* **SSP Runge–Kutta subspace invariance & ODE zero-invariance**:
  `forwardEulerStep_mem_submodule`, `shuOsherStages_mem_submodule`,
  `shuOsherRK3Step_mem_submodule`, `iterate_shuOsherRK3Step_mem_submodule`, continuous-time
  dyadic mean-value zero-invariance `eq_zero_of_hasDerivWithinAt_abs_le` and
  `eq_zero_of_hasDerivWithinAt_abs_le_fintype`, and initial-value sharpness
  `exists_nonzero_of_hasDerivWithinAt_abs_le_without_init`.

## References

* G. Dal Maso, P. G. LeFloch, and F. Murat, *Definition and weak stability of nonconservative
  products*, J. Math. Pures Appl. **74** (1995), no. 6, 483–548.
* S. Gottlieb, C.-W. Shu, and E. Tadmor, *Strong stability-preserving high-order time
  discretization methods*, SIAM Rev. **43** (2001), no. 1, 89–112,
  `doi:10.1137/S003614450036757X`.
* A. Kurganov, S. Noelle, and G. Petrova, *Semidiscrete central-upwind schemes for hyperbolic
  conservation laws and Hamilton–Jacobi equations*, SIAM J. Sci. Comput. **23** (2001), no. 3,
  707–740, `doi:10.1137/S1064827500373413`.
* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, `doi:10.1017/CBO9780511791253`.
* F. Bouchut, *Nonlinear Stability of Finite Volume Methods for Hyperbolic Conservation Laws*,
  Birkhäuser Basel, 2004, `doi:10.1007/b93802`.
* C. Parés, *Numerical methods for nonconservative hyperbolic systems: a theoretical framework*,
  SIAM J. Numer. Anal. **44** (2006), no. 1, 300–321, `doi:10.1137/050628052`.
* C. M. Dafermos, *Hyperbolic Conservation Laws in Continuum Physics*, 3rd ed., Springer,
  Berlin–Heidelberg, 2010, `doi:10.1007/978-3-642-04048-1`.
* M. J. Castro, T. Morales de Luna, and C. Parés, *Well-balanced schemes and path-conservative
  numerical methods*, Handbook of Numerical Analysis **18** (2017), 131–175,
  `doi:10.1016/bs.hna.2016.10.002`.
* M. J. Castro Díaz, A. Kurganov, and T. Morales de Luna, *Path-conservative central-upwind
  schemes for nonconservative hyperbolic systems*, ESAIM Math. Model. Numer. Anal. **53** (2019),
  no. 3, 959–985, `doi:10.1051/m2an/2018077`.
* Alina Chertock, Alexander Kurganov, Michael Redle, Kailiang Wu, *A New Locally Divergence-Free
  Path-Conservative Central-Upwind Scheme for Ideal and Shallow Water Magnetohydrodynamics*,
  arXiv:2212.02682 (2022) (source licensed under CC BY 4.0).

## Tags

finite volume, path-conservative, central-upwind, nonconservative hyperbolic system,
quadrature, SSP Runge-Kutta, subspace invariance
-/

public section

namespace NumericalAnalysis.FiniteVolume

/-! ### 1. Piecewise Linear Cell/Interface Reconstruction and Linear Paths -/

section LinearReconstruction

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- East cell-interface reconstruction $w^{\mathrm{E}} = w + \frac{\Delta x}{2}\,w_x$ for cell
width `dx`, cell-center state `w`, and $x$-slope `wx`. -/
@[expose] noncomputable def reconEast (dx : ℝ) (w wx : E) : E := w + (dx / 2) • wx

theorem reconEast_def (dx : ℝ) (w wx : E) : reconEast dx w wx = w + (dx / 2) • wx := rfl

/-- West cell-interface reconstruction $w^{\mathrm{W}} = w - \frac{\Delta x}{2}\,w_x$ for cell
width `dx`, cell-center state `w`, and $x$-slope `wx`. -/
@[expose] noncomputable def reconWest (dx : ℝ) (w wx : E) : E := w - (dx / 2) • wx

theorem reconWest_def (dx : ℝ) (w wx : E) : reconWest dx w wx = w - (dx / 2) • wx := rfl

/-- North cell-interface reconstruction $w^{\mathrm{N}} = w + \frac{\Delta y}{2}\,w_y$ for cell
height `dy`, cell-center state `w`, and $y$-slope `wy`. -/
@[expose] noncomputable def reconNorth (dy : ℝ) (w wy : E) : E := w + (dy / 2) • wy

theorem reconNorth_def (dy : ℝ) (w wy : E) : reconNorth dy w wy = w + (dy / 2) • wy := rfl

/-- South cell-interface reconstruction $w^{\mathrm{S}} = w - \frac{\Delta y}{2}\,w_y$ for cell
height `dy`, cell-center state `w`, and $y$-slope `wy`. -/
@[expose] noncomputable def reconSouth (dy : ℝ) (w wy : E) : E := w - (dy / 2) • wy

theorem reconSouth_def (dy : ℝ) (w wy : E) : reconSouth dy w wy = w - (dy / 2) • wy := rfl

/-- One-dimensional affine cell reconstruction $\widetilde{w}(x) = w + (x - x_0)\,w_x$ centered
at $x_0 \in \mathbb{R}$. -/
@[expose] def linearCellRecon1D (x₀ : ℝ) (w wx : E) (x : ℝ) : E := w + (x - x₀) • wx

theorem linearCellRecon1D_def (x₀ : ℝ) (w wx : E) (x : ℝ) :
    linearCellRecon1D x₀ w wx x = w + (x - x₀) • wx := rfl

/-- Two-dimensional affine cell reconstruction
$\widetilde{w}(x, y) = w + (x - x_0)\,w_x + (y - y_0)\,w_y$ centered at $(x_0, y_0)$. -/
@[expose] def linearCellRecon2D (x₀ y₀ : ℝ) (w wx wy : E) (x y : ℝ) : E :=
  w + (x - x₀) • wx + (y - y₀) • wy

theorem linearCellRecon2D_def (x₀ y₀ : ℝ) (w wx wy : E) (x y : ℝ) :
    linearCellRecon2D x₀ y₀ w wx wy x y = w + (x - x₀) • wx + (y - y₀) • wy := rfl

/-- Unit-interval linear segment path $\Psi(s) = w_L + s\,(w_R - w_L)$ connecting $w_L$ at $s = 0$
to $w_R$ at $s = 1$. -/
@[expose] def linearPath (wL wR : E) (s : ℝ) : E := wL + s • (wR - wL)

theorem linearPath_def (wL wR : E) (s : ℝ) : linearPath wL wR s = wL + s • (wR - wL) := rfl

@[simp, grind =] theorem linearCellRecon1D_center (x₀ : ℝ) (w wx : E) :
    linearCellRecon1D x₀ w wx x₀ = w := by simp [linearCellRecon1D]

@[simp, grind =] theorem linearCellRecon1D_east (x₀ dx : ℝ) (w wx : E) :
    linearCellRecon1D x₀ w wx (x₀ + dx / 2) = reconEast dx w wx := by
  rw [linearCellRecon1D_def, reconEast_def]; module

@[simp, grind =] theorem linearCellRecon1D_west (x₀ dx : ℝ) (w wx : E) :
    linearCellRecon1D x₀ w wx (x₀ - dx / 2) = reconWest dx w wx := by
  rw [linearCellRecon1D_def, reconWest_def]; module

@[simp, grind =] theorem linearCellRecon2D_center (x₀ y₀ : ℝ) (w wx wy : E) :
    linearCellRecon2D x₀ y₀ w wx wy x₀ y₀ = w := by simp [linearCellRecon2D]

@[simp, grind =] theorem linearCellRecon2D_east (x₀ y₀ dx : ℝ) (w wx wy : E) :
    linearCellRecon2D x₀ y₀ w wx wy (x₀ + dx / 2) y₀ = reconEast dx w wx := by
  rw [linearCellRecon2D_def, reconEast_def]; module

@[simp, grind =] theorem linearCellRecon2D_west (x₀ y₀ dx : ℝ) (w wx wy : E) :
    linearCellRecon2D x₀ y₀ w wx wy (x₀ - dx / 2) y₀ = reconWest dx w wx := by
  rw [linearCellRecon2D_def, reconWest_def]; module

@[simp, grind =] theorem linearCellRecon2D_north (x₀ y₀ dy : ℝ) (w wx wy : E) :
    linearCellRecon2D x₀ y₀ w wx wy x₀ (y₀ + dy / 2) = reconNorth dy w wy := by
  rw [linearCellRecon2D_def, reconNorth_def]; module

@[simp, grind =] theorem linearCellRecon2D_south (x₀ y₀ dy : ℝ) (w wx wy : E) :
    linearCellRecon2D x₀ y₀ w wx wy x₀ (y₀ - dy / 2) = reconSouth dy w wy := by
  rw [linearCellRecon2D_def, reconSouth_def]; module

/-- The left edge of uniform cell $j$ equals $x_j - \Delta x / 2$. -/
theorem cellLeftEdge_eq_cellCenter_sub_half (dx : ℝ) (j : ℤ) :
    cellLeftEdge dx j = cellCenter dx j - dx / 2 := by rw [cellLeftEdge_def, cellCenter_def]; ring

/-- The right edge of uniform cell $j$ equals $x_j + \Delta x / 2$. -/
theorem cellRightEdge_eq_cellCenter_add_half (dx : ℝ) (j : ℤ) :
    cellRightEdge dx j = cellCenter dx j + dx / 2 := by rw [cellRightEdge_def, cellCenter_def]; ring

@[grind =] theorem linearCellRecon1D_cellRightEdge (dx : ℝ) (j : ℤ) (w wx : E) :
    linearCellRecon1D (cellCenter dx j) w wx (cellRightEdge dx j) = reconEast dx w wx := by
  rw [cellRightEdge_eq_cellCenter_add_half, linearCellRecon1D_east]

@[grind =] theorem linearCellRecon1D_cellLeftEdge (dx : ℝ) (j : ℤ) (w wx : E) :
    linearCellRecon1D (cellCenter dx j) w wx (cellLeftEdge dx j) = reconWest dx w wx := by
  rw [cellLeftEdge_eq_cellCenter_sub_half, linearCellRecon1D_west]

@[grind =] theorem linearCellRecon2D_cellRightEdge (dx dy : ℝ) (j k : ℤ) (w wx wy : E) :
    linearCellRecon2D (cellCenter dx j) (cellCenter dy k) w wx wy
      (cellRightEdge dx j) (cellCenter dy k) = reconEast dx w wx := by
  rw [cellRightEdge_eq_cellCenter_add_half, linearCellRecon2D_east]

@[grind =] theorem linearCellRecon2D_cellLeftEdge (dx dy : ℝ) (j k : ℤ) (w wx wy : E) :
    linearCellRecon2D (cellCenter dx j) (cellCenter dy k) w wx wy
      (cellLeftEdge dx j) (cellCenter dy k) = reconWest dx w wx := by
  rw [cellLeftEdge_eq_cellCenter_sub_half, linearCellRecon2D_west]

@[grind =] theorem linearCellRecon2D_cellNorthEdge (dx dy : ℝ) (j k : ℤ) (w wx wy : E) :
    linearCellRecon2D (cellCenter dx j) (cellCenter dy k) w wx wy
      (cellCenter dx j) (cellRightEdge dy k) = reconNorth dy w wy := by
  rw [cellRightEdge_eq_cellCenter_add_half, linearCellRecon2D_north]

@[grind =] theorem linearCellRecon2D_cellSouthEdge (dx dy : ℝ) (j k : ℤ) (w wx wy : E) :
    linearCellRecon2D (cellCenter dx j) (cellCenter dy k) w wx wy
      (cellCenter dx j) (cellLeftEdge dy k) = reconSouth dy w wy := by
  rw [cellLeftEdge_eq_cellCenter_sub_half, linearCellRecon2D_south]

@[simp, grind =] theorem linearPath_zero (wL wR : E) : linearPath wL wR 0 = wL := by
  simp [linearPath]

@[simp, grind =] theorem linearPath_one (wL wR : E) : linearPath wL wR 1 = wR := by
  simp [linearPath]

@[simp, grind =] theorem linearPath_self (w : E) (s : ℝ) : linearPath w w s = w := by
  simp [linearPath]

/-- Sum of East and West interface reconstructions recovers twice the cell-center state. -/
theorem reconEast_add_reconWest (dx : ℝ) (w wx : E) :
    reconEast dx w wx + reconWest dx w wx = (2 : ℝ) • w := by
  rw [reconEast_def, reconWest_def]; module

/-- Difference of East and West interface reconstructions equals $\Delta x \cdot w_x$. -/
theorem reconEast_sub_reconWest (dx : ℝ) (w wx : E) :
    reconEast dx w wx - reconWest dx w wx = dx • wx := by
  rw [reconEast_def, reconWest_def]; module

/-- Sum of North and South interface reconstructions recovers twice the cell-center state. -/
theorem reconNorth_add_reconSouth (dy : ℝ) (w wy : E) :
    reconNorth dy w wy + reconSouth dy w wy = (2 : ℝ) • w := by
  rw [reconNorth_def, reconSouth_def]; module

/-- Difference of North and South interface reconstructions equals $\Delta y \cdot w_y$. -/
theorem reconNorth_sub_reconSouth (dy : ℝ) (w wy : E) :
    reconNorth dy w wy - reconSouth dy w wy = dy • wy := by
  rw [reconNorth_def, reconSouth_def]; module

@[simp, grind =] theorem reconEast_zero_slope (dx : ℝ) (w : E) : reconEast dx w 0 = w := by
  simp [reconEast]

@[simp, grind =] theorem reconWest_zero_slope (dx : ℝ) (w : E) : reconWest dx w 0 = w := by
  simp [reconWest]

@[simp, grind =] theorem reconNorth_zero_slope (dy : ℝ) (w : E) : reconNorth dy w 0 = w := by
  simp [reconNorth]

@[simp, grind =] theorem reconSouth_zero_slope (dy : ℝ) (w : E) : reconSouth dy w 0 = w := by
  simp [reconSouth]

end LinearReconstruction

section LinearMapReconstruction

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

@[simp, grind =] theorem map_reconEast (φ : E →ₗ[ℝ] F) (dx : ℝ) (w wx : E) :
    φ (reconEast dx w wx) = reconEast dx (φ w) (φ wx) := by simp [reconEast]

@[simp, grind =] theorem map_reconWest (φ : E →ₗ[ℝ] F) (dx : ℝ) (w wx : E) :
    φ (reconWest dx w wx) = reconWest dx (φ w) (φ wx) := by simp [reconWest]

@[simp, grind =] theorem map_reconNorth (φ : E →ₗ[ℝ] F) (dy : ℝ) (w wy : E) :
    φ (reconNorth dy w wy) = reconNorth dy (φ w) (φ wy) := by simp [reconNorth]

@[simp, grind =] theorem map_reconSouth (φ : E →ₗ[ℝ] F) (dy : ℝ) (w wy : E) :
    φ (reconSouth dy w wy) = reconSouth dy (φ w) (φ wy) := by simp [reconSouth]

@[simp, grind =] theorem map_linearPath (φ : E →ₗ[ℝ] F) (wL wR : E) (s : ℝ) :
    φ (linearPath wL wR s) = linearPath (φ wL) (φ wR) s := by simp [linearPath]

end LinearMapReconstruction

section LinearPathDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- At every point $x \in \mathbb{R}$, the 1D affine cell reconstruction
`linearCellRecon1D x₀ w wx` has derivative $w_x$. -/
theorem hasDerivAt_linearCellRecon1D (x₀ : ℝ) (w wx : E) (x : ℝ) :
    HasDerivAt (linearCellRecon1D x₀ w wx) wx x := by
  rw [show linearCellRecon1D x₀ w wx = fun y ↦ w + (y - x₀) • wx from rfl]
  simpa only [one_smul] using (((hasDerivAt_id' x).sub_const x₀).smul_const wx).const_add w

/-- At every parameter $s \in \mathbb{R}$, the linear segment path `linearPath wL wR` has
derivative $w_R - w_L$. -/
theorem hasDerivAt_linearPath (wL wR : E) (s : ℝ) :
    HasDerivAt (linearPath wL wR) (wR - wL) s := by
  rw [show linearPath wL wR = fun t ↦ wL + t • (wR - wL) from rfl]
  simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (wR - wL)).const_add wL

end LinearPathDeriv

/-! ### 2. Exact Polynomial and Logarithmic Quadrature (`intervalIntegral`) -/

section ExactQuadrature

private lemma continuous_linearCellRecon1D (x₀ u ux : ℝ) :
    Continuous (linearCellRecon1D x₀ u ux) := by unfold linearCellRecon1D; fun_prop

private lemma continuous_linearPath (uL uR : ℝ) :
    Continuous (linearPath uL uR) := by unfold linearPath; fun_prop

/-- Exact cell integral of a 1D affine reconstruction over
$[x_0 - \Delta x / 2,\, x_0 + \Delta x / 2]$: the slope term integrates to zero by midpoint
symmetry, yielding $u\,\Delta x$. -/
theorem intervalIntegral_linearCellRecon1D (x₀ dx u ux : ℝ) :
    (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2), linearCellRecon1D x₀ u ux x) = u * dx := by
  let F : ℝ → ℝ := fun x ↦ u * (x - x₀) + ux * (x - x₀) ^ 2 / 2
  have hderiv : ∀ x ∈ Set.uIcc (x₀ - dx / 2) (x₀ + dx / 2),
      HasDerivAt F (linearCellRecon1D x₀ u ux x) x := fun x _ ↦ by
    have hsub := (hasDerivAt_id' x).sub_const x₀
    exact ((hsub.const_mul u).add (((hsub.pow 2).const_mul ux).div_const 2)).congr_deriv
      (by simp only [linearCellRecon1D_def, smul_eq_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_linearCellRecon1D x₀ u ux).intervalIntegrable _ _)]
  dsimp only [F]; ring

/-- Exact cell integral of the product of two 1D affine reconstructions over
$[x_0 - \Delta x / 2,\, x_0 + \Delta x / 2]$:
$\int_{x_0 - \Delta x/2}^{x_0 + \Delta x/2} \widetilde{u}(x)\,\widetilde{b}(x)\,dx
= \bigl(u b + \frac{\Delta x^2}{12}\,u_x b_x\bigr)\,\Delta x$. -/
theorem intervalIntegral_mul_linearCellRecon1D (x₀ dx u ux b bx : ℝ) :
    (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
      linearCellRecon1D x₀ u ux x * linearCellRecon1D x₀ b bx x) =
      (u * b + dx ^ 2 / 12 * (ux * bx)) * dx := by
  let F : ℝ → ℝ := fun x ↦ u * b * (x - x₀) + (u * bx + ux * b) * (x - x₀) ^ 2 / 2 +
    (ux * bx) * (x - x₀) ^ 3 / 3
  have hderiv : ∀ x ∈ Set.uIcc (x₀ - dx / 2) (x₀ + dx / 2),
      HasDerivAt F (linearCellRecon1D x₀ u ux x * linearCellRecon1D x₀ b bx x) x := fun x _ ↦ by
    have hsub := (hasDerivAt_id' x).sub_const x₀
    exact (((hsub.const_mul (u * b)).add
      (((hsub.pow 2).const_mul (u * bx + ux * b)).div_const 2)).add
      (((hsub.pow 3).const_mul (ux * bx)).div_const 3)).congr_deriv
      (by simp only [linearCellRecon1D_def, smul_eq_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_linearCellRecon1D x₀ u ux).mul
      (continuous_linearCellRecon1D x₀ b bx)).intervalIntegrable _ _)]
  dsimp only [F]; ring

/-- Exact cell integral of the finite Euclidean inner product of two $n$-component 1D affine
reconstructions over $[x_0 - \Delta x / 2,\, x_0 + \Delta x / 2]$. -/
theorem intervalIntegral_dot_linearCellRecon1D {n : ℕ} (x₀ dx : ℝ) (u ux b bx : Fin n → ℝ) :
    (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
      ∑ i : Fin n, linearCellRecon1D x₀ (u i) (ux i) x *
        linearCellRecon1D x₀ (b i) (bx i) x) =
      (∑ i, u i * b i + dx ^ 2 / 12 * ∑ i, ux i * bx i) * dx := by
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral_mul_linearCellRecon1D]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  · exact fun i _ ↦ ((continuous_linearCellRecon1D x₀ (u i) (ux i)).mul
      (continuous_linearCellRecon1D x₀ (b i) (bx i))).intervalIntegrable _ _

/-- Uniform-grid cell integral of `linearCellRecon1D` over
`[cellLeftEdge dx j, cellRightEdge dx j]`. -/
theorem intervalIntegral_linearCellRecon1D_cell (dx : ℝ) (j : ℤ) (u ux : ℝ) :
    (∫ x in cellLeftEdge dx j..cellRightEdge dx j,
      linearCellRecon1D (cellCenter dx j) u ux x) = u * dx := by
  rw [cellLeftEdge_eq_cellCenter_sub_half, cellRightEdge_eq_cellCenter_add_half,
    intervalIntegral_linearCellRecon1D]

/-- Uniform-grid cell integral of a pairwise product of `linearCellRecon1D` reconstructions over
`[cellLeftEdge dx j, cellRightEdge dx j]`. -/
theorem intervalIntegral_mul_linearCellRecon1D_cell (dx : ℝ) (j : ℤ) (u ux b bx : ℝ) :
    (∫ x in cellLeftEdge dx j..cellRightEdge dx j,
      linearCellRecon1D (cellCenter dx j) u ux x *
        linearCellRecon1D (cellCenter dx j) b bx x) =
      (u * b + dx ^ 2 / 12 * (ux * bx)) * dx := by
  rw [cellLeftEdge_eq_cellCenter_sub_half, cellRightEdge_eq_cellCenter_add_half,
    intervalIntegral_mul_linearCellRecon1D]

/-- Uniform-grid cell integral of the finite inner product of `linearCellRecon1D` reconstructions
over `[cellLeftEdge dx j, cellRightEdge dx j]`. -/
theorem intervalIntegral_dot_linearCellRecon1D_cell {n : ℕ} (dx : ℝ) (j : ℤ)
    (u ux b bx : Fin n → ℝ) :
    (∫ x in cellLeftEdge dx j..cellRightEdge dx j,
      ∑ i : Fin n, linearCellRecon1D (cellCenter dx j) (u i) (ux i) x *
        linearCellRecon1D (cellCenter dx j) (b i) (bx i) x) =
      (∑ i, u i * b i + dx ^ 2 / 12 * ∑ i, ux i * bx i) * dx := by
  rw [cellLeftEdge_eq_cellCenter_sub_half, cellRightEdge_eq_cellCenter_add_half,
    intervalIntegral_dot_linearCellRecon1D]

/-- Closed-form cell quadrature for the ratio $\widetilde{q}(x) / \widetilde{h}(x)$ of two 1D
affine reconstructions over a cell of width `dx`: equals $(q / h)\,\Delta x$ when $h_x = 0$, and
$\frac{q h_x - h q_x}{h_x^2}\ln(h^{\mathrm{E}} / h^{\mathrm{W}}) + \frac{q_x \Delta x}{h_x}$
otherwise. -/
@[expose] noncomputable def affineRatioCellQuad (dx h hx q qx : ℝ) : ℝ :=
  if hx = 0 then (q / h) * dx
  else ((q * hx - h * qx) / hx ^ 2) * Real.log (reconEast dx h hx / reconWest dx h hx) +
    qx * dx / hx

theorem affineRatioCellQuad_def (dx h hx q qx : ℝ) :
    affineRatioCellQuad dx h hx q qx =
      if hx = 0 then (q / h) * dx
      else ((q * hx - h * qx) / hx ^ 2) * Real.log (reconEast dx h hx / reconWest dx h hx) +
        qx * dx / hx := rfl

@[simp, grind =] theorem affineRatioCellQuad_of_eq_zero {hx : ℝ} (hhx : hx = 0) (dx h q qx : ℝ) :
    affineRatioCellQuad dx h hx q qx = (q / h) * dx := by simp [affineRatioCellQuad, hhx]

theorem affineRatioCellQuad_of_ne_zero {hx : ℝ} (hhx : hx ≠ 0) (dx h q qx : ℝ) :
    affineRatioCellQuad dx h hx q qx =
      ((q * hx - h * qx) / hx ^ 2) * Real.log (reconEast dx h hx / reconWest dx h hx) +
        qx * dx / hx := by simp [affineRatioCellQuad, hhx]

private lemma intervalIntegral_div_affine {a b t₀ h hx q qx : ℝ} (hhx : hx ≠ 0)
    (hpos : ∀ t ∈ Set.uIcc a b, 0 < h + (t - t₀) * hx) :
    (∫ t in a..b, (q + (t - t₀) * qx) / (h + (t - t₀) * hx)) =
      ((q * hx - h * qx) / hx ^ 2) *
        Real.log ((h + (b - t₀) * hx) / (h + (a - t₀) * hx)) +
        qx * (b - a) / hx := by
  let F : ℝ → ℝ := fun t ↦
    ((q * hx - h * qx) / hx ^ 2) * Real.log (h + (t - t₀) * hx) + (qx / hx) * (t - t₀)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F ((q + (t - t₀) * qx) / (h + (t - t₀) * hx)) t := by
    intro t ht
    have hne : h + (t - t₀) * hx ≠ 0 := (hpos t ht).ne'
    have hsub := (hasDerivAt_id' t).sub_const t₀
    have hden : HasDerivAt (fun s ↦ h + (s - t₀) * hx) hx t := by
      simpa only [one_mul] using (hsub.mul_const hx).const_add h
    refine (((hden.log hne).const_mul ((q * hx - h * qx) / hx ^ 2)).add
      (hsub.const_mul (qx / hx))).congr_deriv (by grind)
  have hcont : ContinuousOn (fun t ↦ (q + (t - t₀) * qx) / (h + (t - t₀) * hx))
      (Set.uIcc a b) :=
    (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)).div
      (continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
      fun t ht ↦ (hpos t ht).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have ha_pos : 0 < h + (a - t₀) * hx := hpos a Set.left_mem_uIcc
  have hb_pos : 0 < h + (b - t₀) * hx := hpos b Set.right_mem_uIcc
  dsimp only [F]
  calc ((q * hx - h * qx) / hx ^ 2) * Real.log (h + (b - t₀) * hx) + qx / hx * (b - t₀) -
        (((q * hx - h * qx) / hx ^ 2) * Real.log (h + (a - t₀) * hx) + qx / hx * (a - t₀))
      = ((q * hx - h * qx) / hx ^ 2) *
          (Real.log (h + (b - t₀) * hx) - Real.log (h + (a - t₀) * hx)) +
          qx * (b - a) / hx := by ring
    _ = ((q * hx - h * qx) / hx ^ 2) *
          Real.log ((h + (b - t₀) * hx) / (h + (a - t₀) * hx)) +
          qx * (b - a) / hx := by rw [← Real.log_div hb_pos.ne' ha_pos.ne']

private lemma linearCellRecon1D_pos_of_mem_uIcc {x₀ dx h hx : ℝ}
    (hw : 0 < reconWest dx h hx) (he : 0 < reconEast dx h hx)
    {x : ℝ} (hx_mem : x ∈ Set.uIcc (x₀ - dx / 2) (x₀ + dx / 2)) :
    0 < linearCellRecon1D x₀ h hx x := by
  rw [reconWest_def, smul_eq_mul] at hw
  rw [reconEast_def, smul_eq_mul] at he
  rw [linearCellRecon1D_def, smul_eq_mul]
  rcases Set.mem_uIcc.mp hx_mem with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases le_total 0 hx with hhx | hhx <;> nlinarith

/-- **Exact logarithmic cell quadrature**: whenever both reconstructed cell-interface values
`reconWest dx h hx` and `reconEast dx h hx` are strictly positive, the cell integral of
$\widetilde{q}(x) / \widetilde{h}(x)$ over $[x_0 - \Delta x / 2,\, x_0 + \Delta x / 2]$ equals
`affineRatioCellQuad dx h hx q qx`. -/
theorem intervalIntegral_div_linearCellRecon1D (x₀ dx : ℝ) {h hx : ℝ} (q qx : ℝ)
    (hw : 0 < reconWest dx h hx) (he : 0 < reconEast dx h hx) :
    (∫ x in (x₀ - dx / 2)..(x₀ + dx / 2),
      linearCellRecon1D x₀ q qx x / linearCellRecon1D x₀ h hx x) =
      affineRatioCellQuad dx h hx q qx := by
  by_cases hhx : hx = 0
  · subst hhx
    simp only [affineRatioCellQuad_of_eq_zero rfl]
    have hcongr : (fun x ↦ linearCellRecon1D x₀ q qx x / linearCellRecon1D x₀ h 0 x) =
        fun x ↦ h⁻¹ * linearCellRecon1D x₀ q qx x := by
      ext x; simp only [linearCellRecon1D_def, smul_zero, add_zero, div_eq_inv_mul]
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral_linearCellRecon1D]; ring
  · rw [affineRatioCellQuad_of_ne_zero hhx]
    have hpos : ∀ x ∈ Set.uIcc (x₀ - dx / 2) (x₀ + dx / 2), 0 < h + (x - x₀) * hx :=
      fun _ hx_mem ↦ by
        simpa only [linearCellRecon1D_def, smul_eq_mul] using
          linearCellRecon1D_pos_of_mem_uIcc hw he hx_mem
    have hmain := intervalIntegral_div_affine hhx hpos (q := q) (qx := qx)
    simp only [linearCellRecon1D_def, smul_eq_mul]
    rw [hmain]
    have he_eq : h + (x₀ + dx / 2 - x₀) * hx = reconEast dx h hx := by
      rw [reconEast_def, smul_eq_mul]; ring
    have hw_eq : h + (x₀ - dx / 2 - x₀) * hx = reconWest dx h hx := by
      rw [reconWest_def, smul_eq_mul]; ring
    rw [he_eq, hw_eq]
    ring

/-- Uniform-grid wrapper for `intervalIntegral_div_linearCellRecon1D` on cell `j`. -/
theorem intervalIntegral_div_linearCellRecon1D_cell (dx : ℝ) (j : ℤ) {h hx : ℝ} (q qx : ℝ)
    (hw : 0 < reconWest dx h hx) (he : 0 < reconEast dx h hx) :
    (∫ x in cellLeftEdge dx j..cellRightEdge dx j,
      linearCellRecon1D (cellCenter dx j) q qx x /
        linearCellRecon1D (cellCenter dx j) h hx x) =
      affineRatioCellQuad dx h hx q qx := by
  rw [cellLeftEdge_eq_cellCenter_sub_half, cellRightEdge_eq_cellCenter_add_half,
    intervalIntegral_div_linearCellRecon1D (cellCenter dx j) dx q qx hw he]

private lemma tendsto_integral_affine_div (a b q qx : ℝ) {h : ℝ} (hh : 0 < h) :
    Filter.Tendsto (fun ξ ↦ ∫ t in a..b, (q + t * qx) / (h + t * ξ))
      (nhds 0) (nhds (∫ t in a..b, (q + t * qx) / h)) := by
  -- Step 1: Set up uniform spatial, denominator, and integrand-difference constants.
  let R : ℝ := max |a| |b| + 1
  have hR_pos : 0 < R := by positivity
  let δ : ℝ := h / (2 * R)
  let K : ℝ := (|q| + R * |qx|) * R / ((h / 2) * h)
  let C : ℝ := K * |b - a|
  have hC_nonneg : 0 ≤ C := by positivity
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη_pos : 0 < min δ (ε / (C + 1)) :=
    lt_min (div_pos hh (by positivity)) (div_pos hε (by positivity))
  filter_upwards [Metric.ball_mem_nhds 0 hη_pos] with ξ hξ_ball
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hξ_ball
  have hξ_lt_δ : |ξ| < δ := lt_of_lt_of_le hξ_ball (min_le_left _ _)
  have hξ_lt_ε : |ξ| < ε / (C + 1) := lt_of_lt_of_le hξ_ball (min_le_right _ _)
  -- Step 2: Uniform lower bound `h / 2 ≤ h + t * ξ` on `Set.uIcc a b` and integrability.
  have hR_ξ : R * |ξ| ≤ h / 2 := by
    have hmul : R * |ξ| < R * (h / (2 * R)) := mul_lt_mul_of_pos_left hξ_lt_δ hR_pos
    have hcancel : R * (h / (2 * R)) = h / 2 := by field_simp
    linarith
  have ht_abs : ∀ t ∈ Set.uIcc a b, |t| ≤ R := fun t ht ↦ by
    rcases Set.mem_uIcc.mp ht with ⟨_, _⟩ | ⟨_, _⟩ <;>
      (rw [abs_le]; constructor <;> dsimp only [R] <;>
        linarith [le_max_left |a| |b|, le_max_right |a| |b|,
          le_abs_self a, neg_le_abs a, le_abs_self b, neg_le_abs b])
  have hden_ge : ∀ t ∈ Set.uIcc a b, h / 2 ≤ h + t * ξ := fun t ht ↦ by
    have htξ : |t * ξ| ≤ R * |ξ| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (ht_abs t ht) (abs_nonneg ξ)
    linarith [(abs_le.mp htξ).1]
  have hint1 : IntervalIntegrable (fun t ↦ (q + t * qx) / (h + t * ξ))
      MeasureTheory.volume a b :=
    ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).div
      (continuousOn_const.add (continuousOn_id.mul continuousOn_const))
      fun t ht ↦ by change h + t * ξ ≠ 0; linarith [hden_ge t ht]).intervalIntegrable
  have hint0 : IntervalIntegrable (fun t ↦ (q + t * qx) / h) MeasureTheory.volume a b :=
    ((continuous_const.add (continuous_id.mul continuous_const)).div_const h).intervalIntegrable _ _
  -- Step 3: Pointwise `O(|ξ|)` difference bound and integral estimate.
  rw [Real.dist_eq, ← intervalIntegral.integral_sub hint1 hint0, ← Real.norm_eq_abs]
  have hpt : ∀ t ∈ Set.uIoc a b,
      ‖(q + t * qx) / (h + t * ξ) - (q + t * qx) / h‖ ≤ K * |ξ| := fun t ht_ioc ↦ by
    have ht : t ∈ Set.uIcc a b := Set.uIoc_subset_uIcc ht_ioc
    have hge : h / 2 ≤ h + t * ξ := hden_ge t ht
    have hden_pos : 0 < h + t * ξ := by linarith
    rw [Real.norm_eq_abs]
    have hdiff : (q + t * qx) / (h + t * ξ) - (q + t * qx) / h =
        -((q + t * qx) * t * ξ) / ((h + t * ξ) * h) := by
      have hh_ne : h ≠ 0 := hh.ne'
      have hden_ne : h + t * ξ ≠ 0 := hden_pos.ne'
      field_simp; ring
    rw [hdiff, abs_div, abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos hden_pos, abs_of_pos hh]
    have hq_le : |q + t * qx| ≤ |q| + R * |qx| :=
      (abs_add_le q (t * qx)).trans (by
        rw [abs_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (ht_abs t ht) (abs_nonneg qx)) |q|)
    have hnum_le : |q + t * qx| * |t| ≤ (|q| + R * |qx|) * R :=
      mul_le_mul hq_le (ht_abs t ht) (abs_nonneg t) (by positivity)
    calc |q + t * qx| * |t| * |ξ| / ((h + t * ξ) * h)
        ≤ (|q| + R * |qx|) * R * |ξ| / ((h / 2) * h) := by gcongr
      _ = K * |ξ| := by dsimp only [K]; ring
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  have hbound : (C + 1) * |ξ| < ε := (lt_div_iff₀' (by positivity)).mp hξ_lt_ε
  exact lt_of_le_of_lt (hint_le.trans_eq (by dsimp only [C])) (by nlinarith [abs_nonneg ξ])

/-- **Removable-singularity continuity of `affineRatioCellQuad` at $h_x \to 0$**: for $h > 0$,
`affineRatioCellQuad dx h hx q qx` converges to $(q / h)\,\Delta x$ as $h_x \to 0$. -/
theorem tendsto_affineRatioCellQuad_zero {h : ℝ} (hh : 0 < h) (dx q qx : ℝ) :
    Filter.Tendsto (fun hx ↦ affineRatioCellQuad dx h hx q qx)
      (nhds 0) (nhds ((q / h) * dx)) := by
  have hlim0 : (∫ t in (0 - dx / 2)..(0 + dx / 2), (q + t * qx) / h) = (q / h) * dx := by
    simpa [linearCellRecon1D_def, smul_eq_mul] using
      intervalIntegral_div_linearCellRecon1D 0 dx (h := h) (hx := 0) q qx
        (by simpa using hh) (by simpa using hh)
  have hlim := hlim0 ▸ tendsto_integral_affine_div (0 - dx / 2) (0 + dx / 2) q qx hh
  refine hlim.congr' ?_
  have hδ : 0 < h / (|dx| + 1) := div_pos hh (by positivity)
  filter_upwards [Metric.ball_mem_nhds 0 hδ] with hx hhx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hhx
  have hbd : |(dx / 2) * hx| < h := by
    rw [abs_mul, abs_div, Nat.abs_ofNat]
    have h1 : (|dx| + 1) * |hx| < h := (lt_div_iff₀' (by positivity)).mp hhx
    nlinarith [abs_nonneg dx, abs_nonneg hx]
  have hw : 0 < reconWest dx h hx := by rw [reconWest_def, smul_eq_mul]; linarith [abs_lt.mp hbd]
  have he : 0 < reconEast dx h hx := by rw [reconEast_def, smul_eq_mul]; linarith [abs_lt.mp hbd]
  simpa [linearCellRecon1D_def, smul_eq_mul] using
    intervalIntegral_div_linearCellRecon1D 0 dx q qx hw he

/-- Exact unit-interval integral of a linear segment path:
$\int_0^1 \Psi(s)\,ds = \frac{u_L + u_R}{2}$. -/
theorem intervalIntegral_linearPath (uL uR : ℝ) :
    (∫ s in (0 : ℝ)..1, linearPath uL uR s) = (uL + uR) / 2 := by
  let F : ℝ → ℝ := fun s ↦ uL * s + (uR - uL) * s ^ 2 / 2
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (linearPath uL uR s) s := fun s _ ↦
    (((hasDerivAt_id' s).const_mul uL).add
      ((((hasDerivAt_id' s).pow 2).const_mul (uR - uL)).div_const 2)).congr_deriv
      (by simp only [linearPath_def, smul_eq_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_linearPath uL uR).intervalIntegrable _ _)]
  dsimp only [F]; ring

/-- Exact unit-interval integral of the product of two linear segment paths:
$\int_0^1 \Psi_u(s)\,\Psi_b(s)\,ds = \frac{1}{6}(2 u_L b_L + u_L b_R + u_R b_L + 2 u_R b_R)$. -/
theorem intervalIntegral_mul_linearPath (uL uR bL bR : ℝ) :
    (∫ s in (0 : ℝ)..1, linearPath uL uR s * linearPath bL bR s) =
      (2 * uL * bL + uL * bR + uR * bL + 2 * uR * bR) / 6 := by
  let F : ℝ → ℝ := fun s ↦ uL * bL * s + (uL * (bR - bL) + (uR - uL) * bL) * s ^ 2 / 2 +
    (uR - uL) * (bR - bL) * s ^ 3 / 3
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (linearPath uL uR s * linearPath bL bR s) s := fun s _ ↦
    ((((hasDerivAt_id' s).const_mul (uL * bL)).add
      ((((hasDerivAt_id' s).pow 2).const_mul (uL * (bR - bL) + (uR - uL) * bL)).div_const 2)).add
      ((((hasDerivAt_id' s).pow 3).const_mul ((uR - uL) * (bR - bL))).div_const 3)).congr_deriv
      (by simp only [linearPath_def, smul_eq_mul]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (((continuous_linearPath uL uR).mul (continuous_linearPath bL bR)).intervalIntegrable _ _)]
  dsimp only [F]; ring

/-- Exact unit-interval integral of the finite inner product of two $n$-component linear segment
paths. -/
theorem intervalIntegral_dot_linearPath {n : ℕ} (uL uR bL bR : Fin n → ℝ) :
    (∫ s in (0 : ℝ)..1,
      ∑ i : Fin n, linearPath (uL i) (uR i) s * linearPath (bL i) (bR i) s) =
      (2 * ∑ i, uL i * bL i + ∑ i, uL i * bR i +
        ∑ i, uR i * bL i + 2 * ∑ i, uR i * bR i) / 6 := by
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral_mul_linearPath, div_eq_mul_inv]
    rw [← Finset.sum_mul]; congr 1
    simp_rw [Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  · exact fun i _ ↦ ((continuous_linearPath (uL i) (uR i)).mul
      (continuous_linearPath (bL i) (bR i))).intervalIntegrable _ _

/-- Closed-form unit-interval path quadrature for the ratio $\Psi_q(s) / \Psi_h(s)$ of two linear
segment paths: equals $\frac{1}{2}(q_L / h_L + q_R / h_R)$ when $h_R - h_L = 0$, and
$\frac{q_L(h_R - h_L) - h_L(q_R - q_L)}{(h_R - h_L)^2}\ln(h_R / h_L) + \frac{q_R - q_L}{h_R - h_L}$
otherwise. -/
@[expose] noncomputable def affineRatioPathQuad (hL hR qL qR : ℝ) : ℝ :=
  if hR - hL = 0 then (qL / hL + qR / hR) / 2
  else ((qL * (hR - hL) - hL * (qR - qL)) / (hR - hL) ^ 2) * Real.log (hR / hL) +
    (qR - qL) / (hR - hL)

theorem affineRatioPathQuad_def (hL hR qL qR : ℝ) :
    affineRatioPathQuad hL hR qL qR =
      if hR - hL = 0 then (qL / hL + qR / hR) / 2
      else ((qL * (hR - hL) - hL * (qR - qL)) / (hR - hL) ^ 2) * Real.log (hR / hL) +
        (qR - qL) / (hR - hL) := rfl

theorem affineRatioPathQuad_of_sub_eq_zero {hL hR : ℝ} (hh : hR - hL = 0) (qL qR : ℝ) :
    affineRatioPathQuad hL hR qL qR = (qL / hL + qR / hR) / 2 := by
  simp [affineRatioPathQuad, hh]

theorem affineRatioPathQuad_of_sub_ne_zero {hL hR : ℝ} (hh : hR - hL ≠ 0) (qL qR : ℝ) :
    affineRatioPathQuad hL hR qL qR =
      ((qL * (hR - hL) - hL * (qR - qL)) / (hR - hL) ^ 2) * Real.log (hR / hL) +
        (qR - qL) / (hR - hL) := by simp [affineRatioPathQuad, hh]

private lemma linearPath_pos_of_mem_uIcc {hL hR : ℝ} (hL_pos : 0 < hL) (hR_pos : 0 < hR)
    {s : ℝ} (hs : s ∈ Set.uIcc (0 : ℝ) 1) : 0 < linearPath hL hR s := by
  have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using hs
  rw [linearPath_def, smul_eq_mul, show hL + s * (hR - hL) = (1 - s) * hL + s * hR by ring]
  rcases hs_Icc.1.eq_or_lt with rfl | hs0
  · linarith
  · linarith [mul_nonneg (by linarith [hs_Icc.2] : 0 ≤ 1 - s) hL_pos.le, mul_pos hs0 hR_pos]

/-- **Exact logarithmic path quadrature**: whenever both interface states $h_L > 0$ and $h_R > 0$
are strictly positive, the unit-interval integral of $\Psi_q(s) / \Psi_h(s)$ equals
`affineRatioPathQuad hL hR qL qR`. -/
theorem intervalIntegral_div_linearPath {hL hR : ℝ} (qL qR : ℝ)
    (hL_pos : 0 < hL) (hR_pos : 0 < hR) :
    (∫ s in (0 : ℝ)..1, linearPath qL qR s / linearPath hL hR s) =
      affineRatioPathQuad hL hR qL qR := by
  by_cases hh : hR - hL = 0
  · rw [affineRatioPathQuad_of_sub_eq_zero hh, sub_eq_zero.mp hh]
    have hcongr : (fun s ↦ linearPath qL qR s / linearPath hL hL s) =
        fun s ↦ hL⁻¹ * linearPath qL qR s := by
      ext s; simp only [linearPath_self, div_eq_inv_mul]
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral_linearPath]; ring
  · rw [affineRatioPathQuad_of_sub_ne_zero hh]
    have hpos : ∀ s ∈ Set.uIcc (0 : ℝ) 1, 0 < hL + (s - 0) * (hR - hL) :=
      fun _ hs ↦ by
        simpa only [sub_zero, linearPath_def, smul_eq_mul] using
          linearPath_pos_of_mem_uIcc hL_pos hR_pos hs
    have hmain := intervalIntegral_div_affine hh hpos (q := qL) (qx := qR - qL)
    simp only [sub_zero, one_mul, zero_mul, add_zero, add_sub_cancel, mul_one] at hmain
    simpa only [linearPath_def, smul_eq_mul] using hmain

/-- **Removable-singularity continuity of `affineRatioPathQuad` at $h_R \to h_L$**: for $h_L > 0$,
`affineRatioPathQuad hL hR qL qR` converges to $\frac{1}{2}(q_L / h_L + q_R / h_L)$ as
$h_R \to h_L$. -/
theorem tendsto_affineRatioPathQuad_self {hL : ℝ} (hhL : 0 < hL) (qL qR : ℝ) :
    Filter.Tendsto (fun hR ↦ affineRatioPathQuad hL hR qL qR)
      (nhds hL) (nhds ((qL / hL + qR / hL) / 2)) := by
  have hlim0 : (∫ s in (0 : ℝ)..1, (qL + s * (qR - qL)) / hL) =
      (qL / hL + qR / hL) / 2 := by
    rw [← affineRatioPathQuad_of_sub_eq_zero (sub_self hL) qL qR,
      ← intervalIntegral_div_linearPath qL qR hhL hhL]
    congr 1; ext s; rw [linearPath_self]; simp only [linearPath_def, smul_eq_mul]
  have hsub : Filter.Tendsto (fun hR ↦ hR - hL) (nhds hL) (nhds 0) :=
    (continuous_id.sub continuous_const).tendsto' hL 0 (sub_self hL)
  have hlim := (hlim0 ▸ tendsto_integral_affine_div 0 1 qL (qR - qL) hhL).comp hsub
  refine hlim.congr' ?_
  filter_upwards [Metric.ball_mem_nhds hL hhL] with hR hhR
  rw [Metric.mem_ball, Real.dist_eq] at hhR
  have hhR_pos : 0 < hR := by linarith [(abs_lt.mp hhR).1]
  simpa only [Function.comp_apply, linearPath_def, smul_eq_mul] using
    intervalIntegral_div_linearPath qL qR hhL hhR_pos

end ExactQuadrature

/-! ### 3. Kurganov–Tadmor Central-Upwind Flux Bridge and Semi-Discrete 2D PCCU Operator -/

section CentralUpwindBridge

/-- `ℝ`-linear maps commute with `hllStarFlux` (Kurganov–Tadmor central-upwind numerical flux). -/
@[simp, grind =] theorem map_hllStarFlux {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (φ : E →ₗ[ℝ] F) (sL sR : ℝ) (uL uR fL fR : E) :
    φ (hllStarFlux sL sR uL uR fL fR) = hllStarFlux sL sR (φ uL) (φ uR) (φ fL) (φ fR) := by
  rw [hllStarFlux_def, hllStarFlux_def]
  simp only [map_smul, map_add, map_sub]

/-- Whenever an `ℝ`-linear map `φ` vanishes on both left/right states and left/right physical
fluxes across an interface, `φ` vanishes on `hllStarFlux`. -/
theorem map_hllStarFlux_eq_zero {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (φ : E →ₗ[ℝ] F) (sL sR : ℝ) {uL uR fL fR : E}
    (huL : φ uL = 0) (huR : φ uR = 0) (hfL : φ fL = 0) (hfR : φ fR = 0) :
    φ (hllStarFlux sL sR uL uR fL fR) = 0 := by
  rw [map_hllStarFlux, huL, huR, hfL, hfR, hllStarFlux_def]; simp

/-- **Sharp wave-speed-enclosed advection bound for `hllStarFlux`**: if $s_L \le 0 \le s_R$ and
both left and right advection velocities $v_L, v_R$ lie in $[s_L, s_R]$, then
$|F^{\mathrm{HLL}}_*(s_L, s_R; d_L, d_R, v_L d_L, v_R d_R)| \le (s_R - s_L)\max(|d_L|, |d_R|)$. -/
theorem abs_hllStarFlux_advection_le {sL sR vL vR : ℝ} (dL dR : ℝ)
    (hsL : sL ≤ 0) (hsR : 0 ≤ sR)
    (hvL_lo : sL ≤ vL) (hvL_hi : vL ≤ sR)
    (hvR_lo : sL ≤ vR) (hvR_hi : vR ≤ sR) :
    |hllStarFlux sL sR dL dR (vL * dL) (vR * dR)| ≤ (sR - sL) * max |dL| |dR| := by
  rw [hllStarFlux_def]; simp only [smul_eq_mul]
  rcases (sub_nonneg.mpr (hsL.trans hsR)).eq_or_lt with hzero | hpos
  · rw [← hzero, inv_zero, zero_mul, abs_zero, zero_mul]
  · have hdecomp : (sR - sL)⁻¹ * (sR * (vL * dL) - sL * (vR * dR) + sL * sR * (dR - dL)) =
        (sR - sL)⁻¹ * ((sR * (vL - sL)) * dL - ((-sL) * (sR - vR)) * dR) := by ring
    rw [hdecomp, abs_mul, abs_of_pos (inv_pos.mpr hpos)]
    have hcL_nonneg : 0 ≤ sR * (vL - sL) := mul_nonneg hsR (sub_nonneg.mpr hvL_lo)
    have hcR_nonneg : 0 ≤ (-sL) * (sR - vR) :=
      mul_nonneg (neg_nonneg.mpr hsL) (sub_nonneg.mpr hvR_hi)
    have hcL_le : sR * (vL - sL) ≤ sR * (sR - sL) :=
      mul_le_mul_of_nonneg_left (by linarith) hsR
    have hcR_le : (-sL) * (sR - vR) ≤ (-sL) * (sR - sL) :=
      mul_le_mul_of_nonneg_left (by linarith) (neg_nonneg.mpr hsL)
    have hnum : |sR * (vL - sL) * dL - -sL * (sR - vR) * dR| ≤
        (sR - sL) * ((sR - sL) * max |dL| |dR|) := by
      calc |sR * (vL - sL) * dL - -sL * (sR - vR) * dR|
          ≤ |sR * (vL - sL) * dL| + |-sL * (sR - vR) * dR| := abs_sub _ _
        _ = (sR * (vL - sL)) * |dL| + ((-sL) * (sR - vR)) * |dR| := by
            rw [abs_mul (sR * (vL - sL)) dL, abs_mul (-sL * (sR - vR)) dR,
              abs_of_nonneg hcL_nonneg, abs_of_nonneg hcR_nonneg]
        _ ≤ (sR * (sR - sL)) * max |dL| |dR| + ((-sL) * (sR - sL)) * max |dL| |dR| :=
            add_le_add
              (mul_le_mul hcL_le (le_max_left _ _) (abs_nonneg dL) (mul_nonneg hsR hpos.le))
              (mul_le_mul hcR_le (le_max_right _ _) (abs_nonneg dR)
                (mul_nonneg (neg_nonneg.mpr hsL) hpos.le))
        _ = (sR - sL) * ((sR - sL) * max |dL| |dR|) := by ring
    calc (sR - sL)⁻¹ * |sR * (vL - sL) * dL - -sL * (sR - vR) * dR|
        ≤ (sR - sL)⁻¹ * ((sR - sL) * ((sR - sL) * max |dL| |dR|)) :=
          mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hpos.le)
      _ = (sR - sL) * max |dL| |dR| := by rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

end CentralUpwindBridge

section PCCUOperator

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One-dimensional directional semi-discrete PCCU cell-balance operator:
$-\Delta x^{-1}\bigl(\mathcal{F}_R - \mathcal{F}_L - Q_{\mathrm{cell}}
- \frac{s_L^+}{s_L^+ - s_L^-} Q_{\Psi, L}
+ \frac{s_R^-}{s_R^+ - s_R^-} Q_{\Psi, R}\bigr)$. -/
@[expose] noncomputable def pccuDirBalance (dx sLm sLp sRm sRp : ℝ)
    (fluxL fluxR qCell qPsiL qPsiR : E) : E :=
  -(dx⁻¹ • (fluxR - fluxL - qCell - (sLp / (sLp - sLm)) • qPsiL +
    (sRm / (sRp - sRm)) • qPsiR))

theorem pccuDirBalance_def (dx sLm sLp sRm sRp : ℝ) (fluxL fluxR qCell qPsiL qPsiR : E) :
    pccuDirBalance dx sLm sLp sRm sRp fluxL fluxR qCell qPsiL qPsiR =
      -(dx⁻¹ • (fluxR - fluxL - qCell - (sLp / (sLp - sLm)) • qPsiL +
        (sRm / (sRp - sRm)) • qPsiR)) := rfl

/-- Two-dimensional semi-discrete PCCU right-hand side operator combining the $x$-directional and
$y$-directional path-conservative central-upwind cell balances. -/
@[expose] noncomputable def pccuRHS2D (dx dy sWm sWp sEm sEp sSm sSp sNm sNp : ℝ)
    (fluxW fluxE qCell qPsiW qPsiE fluxS fluxN rCell rPsiS rPsiN : E) : E :=
  pccuDirBalance dx sWm sWp sEm sEp fluxW fluxE qCell qPsiW qPsiE +
    pccuDirBalance dy sSm sSp sNm sNp fluxS fluxN rCell rPsiS rPsiN

theorem pccuRHS2D_def (dx dy sWm sWp sEm sEp sSm sSp sNm sNp : ℝ)
    (fluxW fluxE qCell qPsiW qPsiE fluxS fluxN rCell rPsiS rPsiN : E) :
    pccuRHS2D dx dy sWm sWp sEm sEp sSm sSp sNm sNp
      fluxW fluxE qCell qPsiW qPsiE fluxS fluxN rCell rPsiS rPsiN =
      pccuDirBalance dx sWm sWp sEm sEp fluxW fluxE qCell qPsiW qPsiE +
        pccuDirBalance dy sSm sSp sNm sNp fluxS fluxN rCell rPsiS rPsiN := rfl

/-- Well-balanced / constant-state vanishing of `pccuDirBalance` when opposing interface fluxes
coincide and the cell/path nonconservative contributions vanish. -/
theorem pccuDirBalance_eq_zero (dx sLm sLp sRm sRp : ℝ) {fluxL fluxR qCell qPsiL qPsiR : E}
    (hflux : fluxL = fluxR) (hq : qCell = 0) (hqL : qPsiL = 0) (hqR : qPsiR = 0) :
    pccuDirBalance dx sLm sLp sRm sRp fluxL fluxR qCell qPsiL qPsiR = 0 := by
  simp [pccuDirBalance_def, hflux, hq, hqL, hqR]

/-- Well-balanced / constant-state vanishing of `pccuRHS2D` when opposing East/West and North/South
fluxes coincide and all nonconservative contributions vanish. -/
theorem pccuRHS2D_eq_zero (dx dy sWm sWp sEm sEp sSm sSp sNm sNp : ℝ)
    {fluxW fluxE qCell qPsiW qPsiE fluxS fluxN rCell rPsiS rPsiN : E}
    (hfluxX : fluxW = fluxE) (hq : qCell = 0) (hqW : qPsiW = 0) (hqE : qPsiE = 0)
    (hfluxY : fluxS = fluxN) (hr : rCell = 0) (hrS : rPsiS = 0) (hrN : rPsiN = 0) :
    pccuRHS2D dx dy sWm sWp sEm sEp sSm sSp sNm sNp
      fluxW fluxE qCell qPsiW qPsiE fluxS fluxN rCell rPsiS rPsiN = 0 := by
  rw [pccuRHS2D_def, pccuDirBalance_eq_zero dx sWm sWp sEm sEp hfluxX hq hqW hqE,
    pccuDirBalance_eq_zero dy sSm sSp sNm sNp hfluxY hr hrS hrN, add_zero]

end PCCUOperator

section LinearMapPCCU

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

@[simp, grind =] theorem map_pccuDirBalance (φ : E →ₗ[ℝ] F) (dx sLm sLp sRm sRp : ℝ)
    (fluxL fluxR qCell qPsiL qPsiR : E) :
    φ (pccuDirBalance dx sLm sLp sRm sRp fluxL fluxR qCell qPsiL qPsiR) =
      pccuDirBalance dx sLm sLp sRm sRp
        (φ fluxL) (φ fluxR) (φ qCell) (φ qPsiL) (φ qPsiR) := by simp [pccuDirBalance]

@[simp, grind =] theorem map_pccuRHS2D (φ : E →ₗ[ℝ] F) (dx dy sWm sWp sEm sEp sSm sSp sNm sNp : ℝ)
    (fluxW fluxE qCell qPsiW qPsiE fluxS fluxN rCell rPsiS rPsiN : E) :
    φ (pccuRHS2D dx dy sWm sWp sEm sEp sSm sSp sNm sNp
      fluxW fluxE qCell qPsiW qPsiE fluxS fluxN rCell rPsiS rPsiN) =
      pccuRHS2D dx dy sWm sWp sEm sEp sSm sSp sNm sNp
        (φ fluxW) (φ fluxE) (φ qCell) (φ qPsiW) (φ qPsiE)
        (φ fluxS) (φ fluxN) (φ rCell) (φ rPsiS) (φ rPsiN) := by simp [pccuRHS2D]

/-- Linear-functional vanishing of `pccuDirBalance` whenever `φ fluxL = φ fluxR` and `φ`
annihilates the cell and interface nonconservative terms. -/
theorem map_pccuDirBalance_eq_zero (φ : E →ₗ[ℝ] F) (dx sLm sLp sRm sRp : ℝ)
    {fluxL fluxR qCell qPsiL qPsiR : E}
    (hflux : φ fluxL = φ fluxR) (hq : φ qCell = 0)
    (hqL : φ qPsiL = 0) (hqR : φ qPsiR = 0) :
    φ (pccuDirBalance dx sLm sLp sRm sRp fluxL fluxR qCell qPsiL qPsiR) = 0 := by
  rw [map_pccuDirBalance]
  exact pccuDirBalance_eq_zero dx sLm sLp sRm sRp hflux hq hqL hqR

/-- Linear-functional vanishing of `pccuRHS2D` whenever `φ fluxW = φ fluxE`, `φ fluxS = φ fluxN`,
and `φ` annihilates all cell and interface nonconservative terms. -/
theorem map_pccuRHS2D_eq_zero (φ : E →ₗ[ℝ] F) (dx dy sWm sWp sEm sEp sSm sSp sNm sNp : ℝ)
    {fluxW fluxE qCell qPsiW qPsiE fluxS fluxN rCell rPsiS rPsiN : E}
    (hfluxX : φ fluxW = φ fluxE) (hq : φ qCell = 0) (hqW : φ qPsiW = 0) (hqE : φ qPsiE = 0)
    (hfluxY : φ fluxS = φ fluxN) (hr : φ rCell = 0) (hrS : φ rPsiS = 0) (hrN : φ rPsiN = 0) :
    φ (pccuRHS2D dx dy sWm sWp sEm sEp sSm sSp sNm sNp
      fluxW fluxE qCell qPsiW qPsiE fluxS fluxN rCell rPsiS rPsiN) = 0 := by
  rw [map_pccuRHS2D]
  exact pccuRHS2D_eq_zero dx dy sWm sWp sEm sEp sSm sSp sNm sNp
    hfluxX hq hqW hqE hfluxY hr hrS hrN

end LinearMapPCCU

/-! ### 4. Discrete Runge–Kutta Subspace Invariance and Continuous-Time ODE Zero-Invariance -/

section SubspaceInvariance

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Single time-step operator of the optimal 3-stage, 3rd-order Strong-Stability-Preserving
Shu–Osher Runge–Kutta method advancing $u$ by step $\Delta t$ under spatial operator $L$. -/
@[expose] noncomputable def shuOsherRK3Step (L : V → V) (Δt : ℝ) (u : V) : V :=
  shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 3

theorem shuOsherRK3Step_def (L : V → V) (Δt : ℝ) (u : V) :
    shuOsherRK3Step L Δt u = shuOsherStages shuOsherRK3Alpha shuOsherRK3Beta L Δt u 3 := rfl

/-- If an `ℝ`-submodule $S \le V$ is invariant under $L$, then $S$ is invariant under
`forwardEulerStep L τ` for every step size $\tau \in \mathbb{R}$. -/
theorem forwardEulerStep_mem_submodule {S : Submodule ℝ V} {L : V → V}
    (hL : ∀ u ∈ S, L u ∈ S) {τ : ℝ} {u : V} (hu : u ∈ S) :
    forwardEulerStep L τ u ∈ S := by
  rw [forwardEulerStep_apply]; exact S.add_mem hu (S.smul_mem τ (hL u hu))

/-- If an `ℝ`-submodule $S \le V$ is invariant under $L$, then every Shu–Osher Runge–Kutta stage
`shuOsherStages α β L Δt u₀ i` remains in $S$ for arbitrary real coefficients $\alpha, \beta$ and
step size $\Delta t \in \mathbb{R}$. -/
theorem shuOsherStages_mem_submodule {S : Submodule ℝ V} {L : V → V}
    (hL : ∀ u ∈ S, L u ∈ S) (α β : ℕ → ℕ → ℝ) (Δt : ℝ) {u₀ : V} (hu₀ : u₀ ∈ S) (i : ℕ) :
    shuOsherStages α β L Δt u₀ i ∈ S := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    cases i with
    | zero => rw [shuOsherStages_zero]; exact hu₀
    | succ m =>
      rw [shuOsherStages_succ]
      exact S.sum_mem fun k _ ↦
        S.add_mem (S.smul_mem _ (ih k k.isLt)) (S.smul_mem _ (hL _ (ih k k.isLt)))

/-- If an `ℝ`-submodule $S \le V$ is invariant under $L$, then $S$ is invariant under a step of
the 3-stage, 3rd-order Shu–Osher Runge–Kutta method `shuOsherRK3Step L Δt`. -/
theorem shuOsherRK3Step_mem_submodule {S : Submodule ℝ V} {L : V → V}
    (hL : ∀ u ∈ S, L u ∈ S) (Δt : ℝ) {u₀ : V} (hu₀ : u₀ ∈ S) :
    shuOsherRK3Step L Δt u₀ ∈ S := by
  rw [shuOsherRK3Step_def]
  exact shuOsherStages_mem_submodule hL shuOsherRK3Alpha shuOsherRK3Beta Δt hu₀ 3

/-- If an `ℝ`-submodule $S \le V$ is invariant under $L$, then all $n$-fold time-step iterates
`(shuOsherRK3Step L Δt)^[n] u₀` remain in $S$. -/
theorem iterate_shuOsherRK3Step_mem_submodule {S : Submodule ℝ V} {L : V → V}
    (hL : ∀ u ∈ S, L u ∈ S) (Δt : ℝ) {u₀ : V} (hu₀ : u₀ ∈ S) (n : ℕ) :
    (shuOsherRK3Step L Δt)^[n] u₀ ∈ S := by
  induction n with
  | zero => exact hu₀
  | succ m ih => rw [Function.iterate_succ_apply']; exact shuOsherRK3Step_mem_submodule hL Δt ih

end SubspaceInvariance

section ContinuousZeroInvariance

/-- **Continuous-time ODE zero-invariance via mean-value dyadic contraction**: let
$D \colon \mathbb{R} \to \iota \to \mathbb{R}$ be an indexed family of trajectories on $[0, T]$
($T \ge 0$) uniformly bounded by $B \ge 0$, vanishing at $t = 0$, and admitting within-$[0, T]$
derivatives $D'(t, p)$ satisfying the uniform $\ell^\infty$ Lipschitz-type bound
$(\forall q,\, |D(t, q)| \le M) \implies \forall p,\, |D'(t, p)| \le K M$ ($K \ge 0$). Then
$D(t, p) = 0$ for every $t \in [0, T]$ and every $p : \iota$. -/
theorem eq_zero_of_hasDerivWithinAt_abs_le {ι : Type*} {T K B : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hB : 0 ≤ B) {D D' : ℝ → ι → ℝ}
    (h0 : ∀ p, D 0 p = 0)
    (hB_le : ∀ t ∈ Set.Icc 0 T, ∀ p, |D t p| ≤ B)
    (hderiv : ∀ t ∈ Set.Icc 0 T, ∀ p,
      HasDerivWithinAt (fun τ ↦ D τ p) (D' t p) (Set.Icc 0 T) t)
    (hlip : ∀ t ∈ Set.Icc 0 T, ∀ M, 0 ≤ M → (∀ q, |D t q| ≤ M) → ∀ p, |D' t p| ≤ K * M) :
    ∀ t ∈ Set.Icc 0 T, ∀ p, D t p = 0 := by
  -- Step 1: Partition `[0, T]` into `N` subintervals of width `h` with `K * h ≤ 1 / 2`.
  let N : ℕ := Nat.ceil (2 * K * T) + 1
  have hN_pos : 0 < (N : ℝ) := by positivity
  let h : ℝ := T / N
  have hh_nonneg : 0 ≤ h := div_nonneg hT hN_pos.le
  have hKh_le : K * h ≤ 1 / 2 := by
    have hceil : 2 * K * T ≤ (N : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    have hdiv : 2 * K * T / N ≤ 1 := (div_le_one hN_pos).mpr hceil
    have heq : K * h = (2 * K * T / N) / 2 := by dsimp only [h]; ring
    linarith
  have hNh_eq : (N : ℝ) * h = T := mul_div_cancel₀ T hN_pos.ne'
  -- Step 2: Induct across the subintervals `[0, n * h]`.
  suffices hstep : ∀ n ≤ N, ∀ t ∈ Set.Icc 0 ((n : ℝ) * h), ∀ p, D t p = 0 by
    simpa only [hNh_eq] using hstep N le_rfl
  intro n hn
  induction n with
  | zero =>
    intro t ht p
    rw [le_antisymm (by simpa using ht.2) ht.1]; exact h0 p
  | succ n ih =>
    have ih_n := ih (Nat.le_of_succ_le hn)
    let a : ℝ := (n : ℝ) * h
    let b : ℝ := ((n + 1 : ℕ) : ℝ) * h
    have ha_nonneg : 0 ≤ a := mul_nonneg (Nat.cast_nonneg n) hh_nonneg
    have hb_eq : b = a + h := by dsimp only [a, b]; push_cast; ring
    have hab : a ≤ b := by linarith
    have hb_le_T : b ≤ T :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hh_nonneg).trans_eq hNh_eq
    have hsub : Set.Icc a b ⊆ Set.Icc 0 T := fun _ hτ ↦ ⟨ha_nonneg.trans hτ.1, hτ.2.trans hb_le_T⟩
    have hstart : ∀ p, D a p = 0 := ih_n a ⟨ha_nonneg, le_rfl⟩
    -- Step 3: Dyadic contraction `|D t p| ≤ B / 2 ^ m` on `[a, b]` forces `D t p = 0`.
    have hdyadic : ∀ m : ℕ, ∀ t ∈ Set.Icc a b, ∀ p, |D t p| ≤ B / 2 ^ m := by
      intro m
      induction m with
      | zero => exact fun t ht p ↦ by simpa using hB_le t (hsub ht) p
      | succ m ihm =>
        intro t ht p
        let M : ℝ := B / 2 ^ m
        have hM_nonneg : 0 ≤ M := div_nonneg hB (by positivity)
        have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun τ hτ ↦ (hderiv τ (hsub hτ) p).mono hsub)
          (fun τ hτ ↦ (Real.norm_eq_abs _).trans_le (hlip τ (hsub hτ) M hM_nonneg (ihm τ hτ) p))
          ⟨le_rfl, hab⟩ ht
        rw [hstart p, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ht.1)] at hmvt
        calc |D t p| ≤ K * M * (t - a) := hmvt
          _ ≤ K * M * h := mul_le_mul_of_nonneg_left (by linarith [ht.2, hb_eq])
              (mul_nonneg hK hM_nonneg)
          _ = (K * h) * M := by ring
          _ ≤ (1 / 2) * M := mul_le_mul_of_nonneg_right hKh_le hM_nonneg
          _ = B / 2 ^ (m + 1) := by dsimp only [M]; ring
    intro t ht p
    rcases le_total t a with hta | hat
    · exact ih_n t ⟨ht.1, hta⟩ p
    · by_contra hne
      have hpos : 0 < |D t p| := abs_pos.mpr hne
      let m : ℕ := Nat.ceil (B / |D t p|) + 1
      have hm_gt : B / |D t p| < (2 : ℝ) ^ m := by
        calc B / |D t p| ≤ (Nat.ceil (B / |D t p|) : ℝ) := Nat.le_ceil _
          _ < (m : ℝ) := by exact_mod_cast Nat.lt_succ_self _
          _ < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast m.lt_two_pow_self
          _ = (2 : ℝ) ^ m := by push_cast; rfl
      linarith [(div_lt_iff₀ hpos).mp hm_gt,
        (le_div_iff₀ (by positivity)).mp (hdyadic m t ⟨hat, ht.2⟩ p)]

/-- **Finite-index continuous-time ODE zero-invariance**: when `[Finite ι]` (including every
`[Fintype ι]`), continuity of each component on the compact interval `Set.Icc 0 T` (implied by
`HasDerivWithinAt`) automatically supplies a uniform bound $B \ge 0$, so
`eq_zero_of_hasDerivWithinAt_abs_le` holds without an explicit boundedness assumption. -/
theorem eq_zero_of_hasDerivWithinAt_abs_le_fintype {ι : Type*} [Finite ι] {T K : ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) {D D' : ℝ → ι → ℝ}
    (h0 : ∀ p, D 0 p = 0)
    (hderiv : ∀ t ∈ Set.Icc 0 T, ∀ p,
      HasDerivWithinAt (fun τ ↦ D τ p) (D' t p) (Set.Icc 0 T) t)
    (hlip : ∀ t ∈ Set.Icc 0 T, ∀ M, 0 ≤ M → (∀ q, |D t q| ≤ M) → ∀ p, |D' t p| ≤ K * M) :
    ∀ t ∈ Set.Icc 0 T, ∀ p, D t p = 0 := by
  cases nonempty_fintype ι
  let g : ℝ → ℝ := fun τ ↦ ∑ q : ι, |D τ q|
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
    classical
    change ContinuousOn (fun τ ↦ ∑ q ∈ (Finset.univ : Finset ι), |D τ q|) (Set.Icc 0 T)
    refine Finset.induction_on (Finset.univ : Finset ι) (by simpa using continuousOn_const) ?_
    intro q s hqs ih
    simp_rw [Finset.sum_insert hqs]
    exact (continuous_abs.comp_continuousOn fun t ht ↦ (hderiv t ht q).continuousWithinAt).add ih
  obtain ⟨t₀, _, ht₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.mpr hT⟩ hg_cont
  have hB_nonneg : 0 ≤ g t₀ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hB_le : ∀ t ∈ Set.Icc 0 T, ∀ p, |D t p| ≤ g t₀ := fun t ht p ↦
    (Finset.single_le_sum (fun q _ ↦ abs_nonneg (D t q)) (Finset.mem_univ p)).trans (ht₀_max ht)
  exact eq_zero_of_hasDerivWithinAt_abs_le hT hK hB_nonneg h0 hB_le hderiv hlip

/-- **Sharpness witness for initial-value vanishing in `eq_zero_of_hasDerivWithinAt_abs_le`**:
on `Set.Icc 0 1`, the trajectory $D(t, ()) = \exp(t)$ is bounded by $B = \exp(1) \ge 0$,
differentiable within `Set.Icc 0 1` with $D'(t, ()) = \exp(t)$, and satisfies the derivative bound
with $K = 1$, yet $D(1, ()) = \exp(1) \ne 0$ when $D(0, ()) = 0$ is omitted. -/
theorem exists_nonzero_of_hasDerivWithinAt_abs_le_without_init :
    ∃ (D D' : ℝ → Unit → ℝ) (B : ℝ), 0 ≤ B ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p, |D t p| ≤ B) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p,
        HasDerivWithinAt (fun τ ↦ D τ p) (D' t p) (Set.Icc 0 1) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ M, 0 ≤ M → (∀ q, |D t q| ≤ M) → ∀ p, |D' t p| ≤ 1 * M) ∧
      D 1 () ≠ 0 := by
  refine ⟨fun t _ ↦ Real.exp t, fun t _ ↦ Real.exp t, Real.exp 1, (Real.exp_pos 1).le,
    fun t ht _ ↦ (abs_of_pos (Real.exp_pos t)).trans_le (Real.exp_le_exp.mpr ht.2),
    fun t _ _ ↦ (Real.hasDerivAt_exp t).hasDerivWithinAt,
    fun _ _ M _ hM _ ↦ by simpa only [one_mul] using hM (), (Real.exp_pos 1).ne'⟩

end ContinuousZeroInvariance

end NumericalAnalysis.FiniteVolume
