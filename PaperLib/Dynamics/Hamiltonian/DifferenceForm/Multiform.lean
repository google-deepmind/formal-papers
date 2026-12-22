module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Dynamics.Hamiltonian.DifferenceForm.Basic

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quad Lagrangians, Discrete Euler--Lagrange Equations, and Double-Zero Multiforms

This module develops discrete variational calculus on two-dimensional quad lattices and
three-dimensional Lagrangian multiforms over `ℝ`: the 4-quad patch action and rectangular grid
variational equivalence, discrete total-divergence invariance, the 3D multiform cube action and
its eight corner Euler--Lagrange equations, surface deformation invariance under 3-cube closure,
the double-zero variational principle, and concrete discrete-wave and lattice potential KdV (H1)
multiform witnesses.

## Main definitions

- **2D quad Lagrangians & discrete Euler--Lagrange operator**: `PaperLib.Dynamics.quadEval2D`,
  `PaperLib.Dynamics.quadPatchAction`, `PaperLib.Dynamics.siteBump2D`,
  `PaperLib.Dynamics.discreteEulerLagrange`, `PaperLib.Dynamics.quadPartial0`,
  `PaperLib.Dynamics.quadPartial1`, `PaperLib.Dynamics.quadPartial2`,
  `PaperLib.Dynamics.quadPartial3`, `PaperLib.Dynamics.quadFDerivLinear`,
  `PaperLib.Dynamics.rectGridAction`, `PaperLib.Dynamics.totalDivQuadP`,
  `PaperLib.Dynamics.totalDivQuadQ`.
- **3D multiform cube actions & discrete 2-chains**: `PaperLib.Dynamics.cubeEval3D`,
  `PaperLib.Dynamics.cubeBoxAction3D`, `PaperLib.Dynamics.cubeActionFn`,
  `PaperLib.Dynamics.siteBump3D`, `PaperLib.Dynamics.cubeCornerOffset`,
  `PaperLib.Dynamics.cubeVec3D`, `PaperLib.Dynamics.ofCubeVec8`, `PaperLib.Dynamics.quadProj3D`,
  `PaperLib.Dynamics.multiformTwoForm3D`, `PaperLib.Dynamics.plaquetteEval3D`,
  `PaperLib.Dynamics.surfaceAction3D`, `PaperLib.Dynamics.cubeBoundaryChain3D`.
- **Concrete discrete-wave & H1 multiform Lagrangians**:
  `PaperLib.Dynamics.waveQuadLagrangian`, `PaperLib.Dynamics.exactWaveQuadLagrangian`,
  `PaperLib.Dynamics.doubleZeroWaveQuadLagrangian`, `PaperLib.Dynamics.lpKdVQuadLagrangian`,
  `PaperLib.Dynamics.lpKdVD0`, `PaperLib.Dynamics.lpKdVD1`, `PaperLib.Dynamics.lpKdVD2`,
  `PaperLib.Dynamics.lpKdVD3`, `PaperLib.Dynamics.lpKdVLinearSolution`,
  `PaperLib.Dynamics.lpKdVRationalSolution`, `PaperLib.Dynamics.h1MultiformLagrangian`.

## Main results

- **2D variational equivalence & rectangular grid criticality**:
  `PaperLib.Dynamics.hasDerivAt_quadPatchAction_of_hasDerivAt`,
  `PaperLib.Dynamics.hasDerivAt_quadPatchAction_quadPartial`,
  `PaperLib.Dynamics.hasDerivAt_quadPatchAction`,
  `PaperLib.Dynamics.hasDerivAt_quadPatchAction_zero_iff`,
  `PaperLib.Dynamics.rectGridAction_siteBump2D_sub`, `PaperLib.Dynamics.hasDerivAt_rectGridAction`,
  `PaperLib.Dynamics.hasDerivAt_rectGridAction_zero_iff`.
- **Invariance under discrete total divergences**:
  `PaperLib.Dynamics.quadPatchAction_totalDivQuadP_siteBump2D`,
  `PaperLib.Dynamics.quadPatchAction_totalDivQuadQ_siteBump2D`,
  `PaperLib.Dynamics.hasFDerivAt_totalDivQuadP`, `PaperLib.Dynamics.hasFDerivAt_totalDivQuadQ`,
  `PaperLib.Dynamics.discreteEulerLagrange_fwdDiff2P_eq_zero`,
  `PaperLib.Dynamics.discreteEulerLagrange_fwdDiff2Q_eq_zero`,
  `PaperLib.Dynamics.discreteEulerLagrange_add_totalDiv`.
- **3D corner Euler--Lagrange equations & surface invariance**:
  `PaperLib.Dynamics.hasDerivAt_cubeEval3D_corner`, `PaperLib.Dynamics.hasFDerivAt_cubeActionFn`,
  `PaperLib.Dynamics.hasDerivAt_cubeBoxAction3D_corner`,
  `PaperLib.Dynamics.cubeExteriorDeriv_multiformTwoForm3D`,
  `PaperLib.Dynamics.surfaceAction3D_cubeBoundaryChain3D`,
  `PaperLib.Dynamics.surfaceAction3D_eq_of_cubeFlip`.
- **Double-zero variational principle**: `PaperLib.Dynamics.isDoubleZeroCritical_of_bigO`,
  `PaperLib.Dynamics.isDoubleZeroCritical_of_product`,
  `PaperLib.Dynamics.isDoubleZeroCritical_of_bound_F`,
  `PaperLib.Dynamics.cubeClosure_and_cornerCritical_of_doubleZero`.
- **Wave & H1 multiform identities**:
  `PaperLib.Dynamics.discreteEulerLagrange_waveQuadLagrangian_eq_zero`,
  `PaperLib.Dynamics.cubeBoxAction3D_waveQuadLagrangian_eq_zero`,
  `PaperLib.Dynamics.cubeBoxAction3D_exactWaveQuadLagrangian_eq_zero`,
  `PaperLib.Dynamics.cubeBoxAction3D_doubleZeroWaveQuadLagrangian_eq_mul`,
  `PaperLib.Dynamics.hasFDerivAt_lpKdVQuadLagrangian`,
  `PaperLib.Dynamics.discreteEulerLagrange_lpKdV_eq_zero`,
  `PaperLib.Dynamics.lpKdVLinearSolution_critical`,
  `PaperLib.Dynamics.lpKdVRationalSolution_critical`,
  `PaperLib.Dynamics.cubeBoxAction3D_h1MultiformLagrangian_eq_zero`.

## References

- S. Lobb and F. Nijhoff, *Lagrangian multiforms and multidimensional consistency*,
  J. Phys. A: Math. Theor. (2009), doi:10.1088/1751-8113/42/45/454013.
- P. E. Hydon and E. L. Mansfield, *A Variational Complex for Difference Equations*,
  Foundations of Computational Mathematics (2004), doi:10.1007/s10208-002-0071-9.
- A. I. Bobenko and Yu. B. Suris, *Discrete Differential Geometry*,
  Graduate Studies in Mathematics, AMS (2008), doi:10.1090/gsm/098.
* F. W. Nijhoff, D. J. Zhang, *On the Lagrangian multiform structure of the extended lattice
  Boussinesq system*, arXiv:2312.12684 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open Asymptotics Filter
open scoped Topology

/-! ### 2D quad Lagrangians, patch actions, and discrete Euler--Lagrange equations -/

section QuadVariational2D

/-- Evaluate a 4-variable quad Lagrangian `L` on the elementary quad anchored at `(n, m)`. -/
@[expose] def quadEval2D (L : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  L (u n m) (u (n + 1) m) (u n (m + 1)) (u (n + 1) (m + 1))

theorem quadEval2D_def (L : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    quadEval2D L u n m = L (u n m) (u (n + 1) m) (u n (m + 1)) (u (n + 1) (m + 1)) := rfl

@[grind =] theorem quadEval2D_apply (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    quadEval2D L u n m = L (u n m) (u (n + 1) m) (u n (m + 1)) (u (n + 1) (m + 1)) := rfl

/-- The 4-quad patch action around vertex `(n, m)`, summing `quadEval2D L u` over the four
elementary quads sharing `(n, m)`. -/
@[expose] def quadPatchAction (L : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  quadEval2D L u n m + quadEval2D L u (n - 1) m +
    quadEval2D L u n (m - 1) + quadEval2D L u (n - 1) (m - 1)

theorem quadPatchAction_def (L : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    quadPatchAction L u n m = quadEval2D L u n m + quadEval2D L u (n - 1) m +
      quadEval2D L u n (m - 1) + quadEval2D L u (n - 1) (m - 1) := rfl

@[grind =] theorem quadPatchAction_apply (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    quadPatchAction L u n m = quadEval2D L u n m + quadEval2D L u (n - 1) m +
      quadEval2D L u n (m - 1) + quadEval2D L u (n - 1) (m - 1) := rfl

/-- Unit Kronecker impulse supported at lattice site `(n, m) : ℤ × ℤ`. -/
@[expose] def siteBump2D (n m : ℤ) : ℤ → ℤ → ℝ :=
  fun i j ↦ if i = n ∧ j = m then 1 else 0

theorem siteBump2D_def (n m : ℤ) :
    siteBump2D n m = fun i j ↦ if i = n ∧ j = m then 1 else 0 := rfl

@[grind =] theorem siteBump2D_apply (n m i j : ℤ) :
    siteBump2D n m i j = if i = n ∧ j = m then 1 else 0 := rfl

theorem siteBump2D_self (n m : ℤ) : siteBump2D n m n m = 1 := by
  simp only [siteBump2D_apply, and_self, ↓reduceIte]

theorem siteBump2D_of_ne {n m i j : ℤ} (h : i ≠ n ∨ j ≠ m) : siteBump2D n m i j = 0 := by
  rw [siteBump2D_apply, ite_eq_right_iff]; intro h'; exact absurd h' (by tauto)

/-- Discrete Euler--Lagrange expression assembled from four 4-variable partial derivative functions
`(dL₀, dL₁, dL₂, dL₃)` on the four quads sharing `(n, m)`. -/
@[expose] def discreteEulerLagrange (dL₀ dL₁ dL₂ dL₃ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) : ℝ :=
  quadEval2D dL₀ u n m + quadEval2D dL₁ u (n - 1) m +
    quadEval2D dL₂ u n (m - 1) + quadEval2D dL₃ u (n - 1) (m - 1)

theorem discreteEulerLagrange_def (dL₀ dL₁ dL₂ dL₃ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m =
      quadEval2D dL₀ u n m + quadEval2D dL₁ u (n - 1) m +
        quadEval2D dL₂ u n (m - 1) + quadEval2D dL₃ u (n - 1) (m - 1) := rfl

@[grind =] theorem discreteEulerLagrange_apply (dL₀ dL₁ dL₂ dL₃ : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m =
      quadEval2D dL₀ u n m + quadEval2D dL₁ u (n - 1) m +
        quadEval2D dL₂ u n (m - 1) + quadEval2D dL₃ u (n - 1) (m - 1) := rfl

/-- Canonical partial derivative of `L` in its first argument `x₀₀`. -/
@[expose] noncomputable def quadPartial0 (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  deriv (fun x ↦ L x x₁₀ x₀₁ x₁₁) x₀₀

theorem quadPartial0_def (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    quadPartial0 L x₀₀ x₁₀ x₀₁ x₁₁ = deriv (fun x ↦ L x x₁₀ x₀₁ x₁₁) x₀₀ := rfl

@[grind =] theorem quadPartial0_apply (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    quadPartial0 L x₀₀ x₁₀ x₀₁ x₁₁ = deriv (fun x ↦ L x x₁₀ x₀₁ x₁₁) x₀₀ := rfl

/-- Canonical partial derivative of `L` in its second argument `x₁₀`. -/
@[expose] noncomputable def quadPartial1 (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  deriv (fun x ↦ L x₀₀ x x₀₁ x₁₁) x₁₀

theorem quadPartial1_def (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    quadPartial1 L x₀₀ x₁₀ x₀₁ x₁₁ = deriv (fun x ↦ L x₀₀ x x₀₁ x₁₁) x₁₀ := rfl

@[grind =] theorem quadPartial1_apply (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    quadPartial1 L x₀₀ x₁₀ x₀₁ x₁₁ = deriv (fun x ↦ L x₀₀ x x₀₁ x₁₁) x₁₀ := rfl

/-- Canonical partial derivative of `L` in its third argument `x₀₁`. -/
@[expose] noncomputable def quadPartial2 (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  deriv (fun x ↦ L x₀₀ x₁₀ x x₁₁) x₀₁

theorem quadPartial2_def (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    quadPartial2 L x₀₀ x₁₀ x₀₁ x₁₁ = deriv (fun x ↦ L x₀₀ x₁₀ x x₁₁) x₀₁ := rfl

@[grind =] theorem quadPartial2_apply (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    quadPartial2 L x₀₀ x₁₀ x₀₁ x₁₁ = deriv (fun x ↦ L x₀₀ x₁₀ x x₁₁) x₀₁ := rfl

/-- Canonical partial derivative of `L` in its fourth argument `x₁₁`. -/
@[expose] noncomputable def quadPartial3 (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  deriv (fun x ↦ L x₀₀ x₁₀ x₀₁ x) x₁₁

theorem quadPartial3_def (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    quadPartial3 L x₀₀ x₁₀ x₀₁ x₁₁ = deriv (fun x ↦ L x₀₀ x₁₀ x₀₁ x) x₁₁ := rfl

@[grind =] theorem quadPartial3_apply (L : ℝ → ℝ → ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    quadPartial3 L x₀₀ x₁₀ x₀₁ x₁₁ = deriv (fun x ↦ L x₀₀ x₁₀ x₀₁ x) x₁₁ := rfl

/-- Continuous linear functional on `ℝ × ℝ × ℝ × ℝ` with components `(d₀, d₁, d₂, d₃)`. -/
@[expose] def quadFDerivLinear (d₀ d₁ d₂ d₃ : ℝ) : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ where
  toFun p := d₀ * p.1 + d₁ * p.2.1 + d₂ * p.2.2.1 + d₃ * p.2.2.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; ring
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring
  cont := by fun_prop

@[simp, grind =] theorem quadFDerivLinear_apply (d₀ d₁ d₂ d₃ : ℝ) (p : ℝ × ℝ × ℝ × ℝ) :
    quadFDerivLinear d₀ d₁ d₂ d₃ p =
      d₀ * p.1 + d₁ * p.2.1 + d₂ * p.2.2.1 + d₃ * p.2.2.2 := rfl

private theorem hasFDerivAt_quad0 (x : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)) x :=
  hasFDerivAt_fst

private theorem hasFDerivAt_quad1 (x : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ))) x :=
  hasFDerivAt_snd.fst

private theorem hasFDerivAt_quad2 (x : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) x :=
  hasFDerivAt_snd.snd.fst

private theorem hasFDerivAt_quad3 (x : ℝ × ℝ × ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ w.2.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
          (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ × ℝ)))) x :=
  hasFDerivAt_snd.snd.snd

private theorem hasDerivAt_quad_perturbation {L : ℝ → ℝ → ℝ → ℝ → ℝ}
    {d₀ d₁ d₂ d₃ x₀₀ x₁₀ x₀₁ x₁₁ v₀ v₁ v₂ v₃ : ℝ}
    (hL : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear d₀ d₁ d₂ d₃) (x₀₀, x₁₀, x₀₁, x₁₁)) :
    HasDerivAt
      (fun ε ↦ L (x₀₀ + ε * v₀) (x₁₀ + ε * v₁) (x₀₁ + ε * v₂) (x₁₁ + ε * v₃))
      (d₀ * v₀ + d₁ * v₁ + d₂ * v₂ + d₃ * v₃) 0 := by
  have mk : ∀ a b : ℝ, HasDerivAt (fun ε : ℝ ↦ a + ε * b) b 0 := fun a b ↦
    (((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).congr_deriv (one_mul b)
  have hγ := (mk x₀₀ v₀).prodMk ((mk x₁₀ v₁).prodMk ((mk x₀₁ v₂).prodMk (mk x₁₁ v₃)))
  have hL' : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear d₀ d₁ d₂ d₃)
      (x₀₀ + 0 * v₀, x₁₀ + 0 * v₁, x₀₁ + 0 * v₂, x₁₁ + 0 * v₃) := by
    simpa only [zero_mul, add_zero] using hL
  exact hL'.comp_hasDerivAt 0 hγ

/-- **Variational equivalence on a 4-quad patch (from 1D coordinate derivatives)**:
differentiating `quadPatchAction L (u + ε * siteBump2D n m) n m` at `ε = 0` yields
`discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m`. -/
theorem hasDerivAt_quadPatchAction_of_hasDerivAt
    (L dL₀ dL₁ dL₂ dL₃ : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ)
    (h0 : HasDerivAt (fun x ↦ L x (u (n + 1) m) (u n (m + 1)) (u (n + 1) (m + 1)))
      (quadEval2D dL₀ u n m) (u n m))
    (h1 : HasDerivAt (fun x ↦ L (u (n - 1) m) x (u (n - 1) (m + 1)) (u n (m + 1)))
      (quadEval2D dL₁ u (n - 1) m) (u n m))
    (h2 : HasDerivAt (fun x ↦ L (u n (m - 1)) (u (n + 1) (m - 1)) x (u (n + 1) m))
      (quadEval2D dL₂ u n (m - 1)) (u n m))
    (h3 : HasDerivAt (fun x ↦ L (u (n - 1) (m - 1)) (u n (m - 1)) (u (n - 1) m) x)
      (quadEval2D dL₃ u (n - 1) (m - 1)) (u n m)) :
    HasDerivAt
      (fun ε ↦ quadPatchAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) n m)
      (discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m) 0 := by
  have hid : HasDerivAt (fun ε : ℝ ↦ u n m + ε) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (u n m)
  have q0 : HasDerivAt (fun ε : ℝ ↦ quadEval2D L (fun i j ↦ u i j + ε * siteBump2D n m i j) n m)
      (quadEval2D dL₀ u n m) 0 := by
    have hs : (fun ε : ℝ ↦ quadEval2D L (fun i j ↦ u i j + ε * siteBump2D n m i j) n m) =
        fun ε ↦ L (u n m + ε) (u (n + 1) m) (u n (m + 1)) (u (n + 1) (m + 1)) := by
      ext ε; simp [quadEval2D_apply, siteBump2D_apply]
    have h0' : HasDerivAt (fun x ↦ L x (u (n + 1) m) (u n (m + 1)) (u (n + 1) (m + 1)))
        (quadEval2D dL₀ u n m) (u n m + 0) := (add_zero (u n m)).symm ▸ h0
    rw [hs]; exact (h0'.comp (0 : ℝ) hid).congr_deriv (mul_one _)
  have q1 : HasDerivAt
      (fun ε : ℝ ↦ quadEval2D L (fun i j ↦ u i j + ε * siteBump2D n m i j) (n - 1) m)
      (quadEval2D dL₁ u (n - 1) m) 0 := by
    have hs : (fun ε : ℝ ↦
        quadEval2D L (fun i j ↦ u i j + ε * siteBump2D n m i j) (n - 1) m) =
        fun ε ↦ L (u (n - 1) m) (u n m + ε) (u (n - 1) (m + 1)) (u n (m + 1)) := by
      ext ε; simp [quadEval2D_apply, siteBump2D_apply]
    have h1' : HasDerivAt (fun x ↦ L (u (n - 1) m) x (u (n - 1) (m + 1)) (u n (m + 1)))
        (quadEval2D dL₁ u (n - 1) m) (u n m + 0) := (add_zero (u n m)).symm ▸ h1
    rw [hs]; exact (h1'.comp (0 : ℝ) hid).congr_deriv (mul_one _)
  have q2 : HasDerivAt
      (fun ε : ℝ ↦ quadEval2D L (fun i j ↦ u i j + ε * siteBump2D n m i j) n (m - 1))
      (quadEval2D dL₂ u n (m - 1)) 0 := by
    have hs : (fun ε : ℝ ↦
        quadEval2D L (fun i j ↦ u i j + ε * siteBump2D n m i j) n (m - 1)) =
        fun ε ↦ L (u n (m - 1)) (u (n + 1) (m - 1)) (u n m + ε) (u (n + 1) m) := by
      ext ε; simp [quadEval2D_apply, siteBump2D_apply]
    have h2' : HasDerivAt (fun x ↦ L (u n (m - 1)) (u (n + 1) (m - 1)) x (u (n + 1) m))
        (quadEval2D dL₂ u n (m - 1)) (u n m + 0) := (add_zero (u n m)).symm ▸ h2
    rw [hs]; exact (h2'.comp (0 : ℝ) hid).congr_deriv (mul_one _)
  have q3 : HasDerivAt
      (fun ε : ℝ ↦ quadEval2D L (fun i j ↦ u i j + ε * siteBump2D n m i j) (n - 1) (m - 1))
      (quadEval2D dL₃ u (n - 1) (m - 1)) 0 := by
    have hs : (fun ε : ℝ ↦
        quadEval2D L (fun i j ↦ u i j + ε * siteBump2D n m i j) (n - 1) (m - 1)) =
        fun ε ↦ L (u (n - 1) (m - 1)) (u n (m - 1)) (u (n - 1) m) (u n m + ε) := by
      ext ε; simp [quadEval2D_apply, siteBump2D_apply]
    have h3' : HasDerivAt (fun x ↦ L (u (n - 1) (m - 1)) (u n (m - 1)) (u (n - 1) m) x)
        (quadEval2D dL₃ u (n - 1) (m - 1)) (u n m + 0) := (add_zero (u n m)).symm ▸ h3
    rw [hs]; exact (h3'.comp (0 : ℝ) hid).congr_deriv (mul_one _)
  exact ((q0.add q1).add q2).add q3

/-- **Canonical coordinate-derivative variational equivalence on a 4-quad patch**:
when `L` is coordinatewise differentiable in the four corner slots entering `(n, m)`,
differentiating `quadPatchAction L (u + ε * siteBump2D n m) n m` at `ε = 0` yields
`discreteEulerLagrange (quadPartial0 L) (quadPartial1 L) (quadPartial2 L) (quadPartial3 L) u n m`.
-/
theorem hasDerivAt_quadPatchAction_quadPartial
    (L : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ)
    (h0 : DifferentiableAt ℝ (fun x ↦ L x (u (n + 1) m) (u n (m + 1)) (u (n + 1) (m + 1)))
      (u n m))
    (h1 : DifferentiableAt ℝ (fun x ↦ L (u (n - 1) m) x (u (n - 1) (m + 1)) (u n (m + 1)))
      (u n m))
    (h2 : DifferentiableAt ℝ (fun x ↦ L (u n (m - 1)) (u (n + 1) (m - 1)) x (u (n + 1) m))
      (u n m))
    (h3 : DifferentiableAt ℝ
      (fun x ↦ L (u (n - 1) (m - 1)) (u n (m - 1)) (u (n - 1) m) x) (u n m)) :
    HasDerivAt
      (fun ε ↦ quadPatchAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) n m)
      (discreteEulerLagrange (quadPartial0 L) (quadPartial1 L)
        (quadPartial2 L) (quadPartial3 L) u n m) 0 := by
  refine hasDerivAt_quadPatchAction_of_hasDerivAt L (quadPartial0 L) (quadPartial1 L)
    (quadPartial2 L) (quadPartial3 L) u n m ?_ ?_ ?_ ?_
  · simpa only [quadEval2D_apply, quadPartial0_apply] using h0.hasDerivAt
  · simpa only [quadEval2D_apply, quadPartial1_apply, sub_add_cancel] using h1.hasDerivAt
  · simpa only [quadEval2D_apply, quadPartial2_apply, sub_add_cancel] using h2.hasDerivAt
  · simpa only [quadEval2D_apply, quadPartial3_apply, sub_add_cancel] using h3.hasDerivAt

private theorem hasDerivAt_comp_sub {f : ℝ → ℝ} {d x₀ : ℝ}
    (hf : HasDerivAt f d 0) : HasDerivAt (fun x ↦ f (x - x₀)) d x₀ :=
  (hf.comp_of_eq x₀ ((hasDerivAt_id x₀).sub_const x₀) (sub_self x₀).symm).congr_deriv (mul_one d)

/-- **Variational equivalence on a 4-quad patch (from Fréchet derivatives)**: if `L` is Fréchet
differentiable with partial derivatives `(dL₀, dL₁, dL₂, dL₃)` on the four quads sharing `(n, m)`,
then `quadPatchAction L (u + ε * siteBump2D n m) n m` has derivative
`discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m` at `ε = 0`. -/
theorem hasDerivAt_quadPatchAction
    (L dL₀ dL₁ dL₂ dL₃ : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ)
    (h00 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear (quadEval2D dL₀ u n m) (quadEval2D dL₁ u n m)
        (quadEval2D dL₂ u n m) (quadEval2D dL₃ u n m))
      (u n m, u (n + 1) m, u n (m + 1), u (n + 1) (m + 1)))
    (h10 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear (quadEval2D dL₀ u (n - 1) m) (quadEval2D dL₁ u (n - 1) m)
        (quadEval2D dL₂ u (n - 1) m) (quadEval2D dL₃ u (n - 1) m))
      (u (n - 1) m, u (n - 1 + 1) m, u (n - 1) (m + 1), u (n - 1 + 1) (m + 1)))
    (h01 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear (quadEval2D dL₀ u n (m - 1)) (quadEval2D dL₁ u n (m - 1))
        (quadEval2D dL₂ u n (m - 1)) (quadEval2D dL₃ u n (m - 1)))
      (u n (m - 1), u (n + 1) (m - 1), u n (m - 1 + 1), u (n + 1) (m - 1 + 1)))
    (h11 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear (quadEval2D dL₀ u (n - 1) (m - 1)) (quadEval2D dL₁ u (n - 1) (m - 1))
        (quadEval2D dL₂ u (n - 1) (m - 1)) (quadEval2D dL₃ u (n - 1) (m - 1)))
      (u (n - 1) (m - 1), u (n - 1 + 1) (m - 1),
        u (n - 1) (m - 1 + 1), u (n - 1 + 1) (m - 1 + 1))) :
    HasDerivAt
      (fun ε ↦ quadPatchAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) n m)
      (discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m) 0 := by
  have hn : n - 1 + 1 = n := by omega
  have hm : m - 1 + 1 = m := by omega
  refine hasDerivAt_quadPatchAction_of_hasDerivAt L dL₀ dL₁ dL₂ dL₃ u n m ?_ ?_ ?_ ?_
  · simpa using hasDerivAt_comp_sub (x₀ := u n m)
      (hasDerivAt_quad_perturbation (v₀ := 1) (v₁ := 0) (v₂ := 0) (v₃ := 0) h00)
  · rw [hn] at h10
    simpa using hasDerivAt_comp_sub (x₀ := u n m)
      (hasDerivAt_quad_perturbation (v₀ := 0) (v₁ := 1) (v₂ := 0) (v₃ := 0) h10)
  · rw [hm] at h01
    simpa using hasDerivAt_comp_sub (x₀ := u n m)
      (hasDerivAt_quad_perturbation (v₀ := 0) (v₁ := 0) (v₂ := 1) (v₃ := 0) h01)
  · rw [hn, hm] at h11
    simpa using hasDerivAt_comp_sub (x₀ := u n m)
      (hasDerivAt_quad_perturbation (v₀ := 0) (v₁ := 0) (v₂ := 0) (v₃ := 1) h11)

/-- Stationarity of the 4-quad patch action at `(n, m)` is equivalent to the vanishing of the
discrete Euler--Lagrange equation `discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m = 0`. -/
theorem hasDerivAt_quadPatchAction_zero_iff
    {L dL₀ dL₁ dL₂ dL₃ : ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℤ → ℤ → ℝ} {n m : ℤ}
    (hd : HasDerivAt
      (fun ε ↦ quadPatchAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) n m)
      (discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m) 0) :
    HasDerivAt
      (fun ε ↦ quadPatchAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) n m) 0 0 ↔
      discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m = 0 :=
  ⟨fun h0 ↦ hd.unique h0, fun h0 ↦ h0 ▸ hd⟩

end QuadVariational2D

/-! ### Rectangular grid action and interior variational criticality -/

section RectGridAction

/-- Rectangular grid action `S_{M, N}[u]` summing `quadEval2D L u` over `[0, M) × [0, N)`. -/
@[expose] def rectGridAction (L : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ) (M N : ℕ) : ℝ :=
  ∑ p ∈ Finset.Ico (0 : ℤ) M, ∑ q ∈ Finset.Ico (0 : ℤ) N, quadEval2D L u p q

theorem rectGridAction_def (L : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ) (M N : ℕ) :
    rectGridAction L u M N =
      ∑ p ∈ Finset.Ico (0 : ℤ) M, ∑ q ∈ Finset.Ico (0 : ℤ) N, quadEval2D L u p q := rfl

@[grind =] theorem rectGridAction_apply (L : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (M N : ℕ) :
    rectGridAction L u M N =
      ∑ p ∈ Finset.Ico (0 : ℤ) M, ∑ q ∈ Finset.Ico (0 : ℤ) N, quadEval2D L u p q := rfl

private theorem sum_Ico_eq_add_of_zero {a b : ℤ} {s : Finset ℤ} (hab : a ≠ b)
    (ha : a ∈ s) (hb : b ∈ s) (f : ℤ → ℝ) (hf : ∀ x ∈ s, x ≠ a → x ≠ b → f x = 0) :
    ∑ x ∈ s, f x = f a + f b := by
  rw [← Finset.add_sum_erase s f ha]
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  rw [← Finset.add_sum_erase (s.erase a) f hb']
  have hrest : ∑ x ∈ (s.erase a).erase b, f x = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rcases Finset.mem_erase.mp hx with ⟨hxb, hx'⟩
    rcases Finset.mem_erase.mp hx' with ⟨hxa, hxs⟩
    exact hf x hxs hxa hxb
  rw [hrest, add_zero]

/-- Perturbing an interior site `(n, m)` in `rectGridAction` changes the action by the exact same
increment as perturbing `(n, m)` in `quadPatchAction`. -/
theorem rectGridAction_siteBump2D_sub (L : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ)
    {M N : ℕ} {n m : ℤ} (hn : 1 ≤ n ∧ n + 1 ≤ (M : ℤ)) (hm : 1 ≤ m ∧ m + 1 ≤ (N : ℤ))
    (ε : ℝ) :
    rectGridAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) M N - rectGridAction L u M N =
      quadPatchAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) n m -
        quadPatchAction L u n m := by
  let u' : ℤ → ℤ → ℝ := fun i j ↦ u i j + ε * siteBump2D n m i j
  let Δ : ℤ → ℤ → ℝ := fun p q ↦ quadEval2D L u' p q - quadEval2D L u p q
  have hΔp : ∀ p q, p ≠ n - 1 → p ≠ n → Δ p q = 0 := fun p q _ hp2 ↦ by
    have hp1' : p + 1 ≠ n := by omega
    simp [Δ, u', quadEval2D_apply, siteBump2D_apply, hp2, hp1']
  have hΔq : ∀ p q, q ≠ m - 1 → q ≠ m → Δ p q = 0 := fun p q _ hq2 ↦ by
    have hq1' : q + 1 ≠ m := by omega
    simp [Δ, u', quadEval2D_apply, siteBump2D_apply, hq2, hq1']
  have hsub : rectGridAction L u' M N - rectGridAction L u M N =
      ∑ p ∈ Finset.Ico (0 : ℤ) M, ∑ q ∈ Finset.Ico (0 : ℤ) N, Δ p q := by
    simp only [rectGridAction_apply, Δ, ← Finset.sum_sub_distrib]
  rw [hsub]
  rw [sum_Ico_eq_add_of_zero (by omega) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) _
    (fun p _ hp1 hp2 ↦ Finset.sum_eq_zero fun q _ ↦ hΔp p q hp1 hp2)]
  rw [sum_Ico_eq_add_of_zero (by omega) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) _
    (fun q _ hq1 hq2 ↦ hΔq (n - 1) q hq1 hq2)]
  rw [sum_Ico_eq_add_of_zero (by omega) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
    (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) _
    (fun q _ hq1 hq2 ↦ hΔq n q hq1 hq2)]
  simp only [Δ, quadPatchAction_apply]; ring

/-- **Interior site criticality for rectangular grid actions**: for any interior vertex
`(n, m)` (`1 ≤ n`, `n + 1 ≤ M`, `1 ≤ m`, `m + 1 ≤ N`), differentiating `rectGridAction` along
`siteBump2D n m` at `ε = 0` yields `discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m`. -/
theorem hasDerivAt_rectGridAction
    (L dL₀ dL₁ dL₂ dL₃ : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℝ)
    {M N : ℕ} {n m : ℤ} (hn : 1 ≤ n ∧ n + 1 ≤ (M : ℤ)) (hm : 1 ≤ m ∧ m + 1 ≤ (N : ℤ))
    (h00 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear (quadEval2D dL₀ u n m) (quadEval2D dL₁ u n m)
        (quadEval2D dL₂ u n m) (quadEval2D dL₃ u n m))
      (u n m, u (n + 1) m, u n (m + 1), u (n + 1) (m + 1)))
    (h10 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear (quadEval2D dL₀ u (n - 1) m) (quadEval2D dL₁ u (n - 1) m)
        (quadEval2D dL₂ u (n - 1) m) (quadEval2D dL₃ u (n - 1) m))
      (u (n - 1) m, u (n - 1 + 1) m, u (n - 1) (m + 1), u (n - 1 + 1) (m + 1)))
    (h01 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear (quadEval2D dL₀ u n (m - 1)) (quadEval2D dL₁ u n (m - 1))
        (quadEval2D dL₂ u n (m - 1)) (quadEval2D dL₃ u n (m - 1)))
      (u n (m - 1), u (n + 1) (m - 1), u n (m - 1 + 1), u (n + 1) (m - 1 + 1)))
    (h11 : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ L p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear (quadEval2D dL₀ u (n - 1) (m - 1)) (quadEval2D dL₁ u (n - 1) (m - 1))
        (quadEval2D dL₂ u (n - 1) (m - 1)) (quadEval2D dL₃ u (n - 1) (m - 1)))
      (u (n - 1) (m - 1), u (n - 1 + 1) (m - 1),
        u (n - 1) (m - 1 + 1), u (n - 1 + 1) (m - 1 + 1))) :
    HasDerivAt
      (fun ε ↦ rectGridAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) M N)
      (discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m) 0 := by
  have hpatch := hasDerivAt_quadPatchAction L dL₀ dL₁ dL₂ dL₃ u n m h00 h10 h01 h11
  have heq : (fun ε ↦ rectGridAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) M N) =
      fun ε ↦ (rectGridAction L u M N - quadPatchAction L u n m) +
        quadPatchAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) n m := by
    ext ε; linarith [rectGridAction_siteBump2D_sub L u hn hm ε]
  rw [heq]
  exact hpatch.const_add (rectGridAction L u M N - quadPatchAction L u n m)

theorem hasDerivAt_rectGridAction_zero_iff
    {L dL₀ dL₁ dL₂ dL₃ : ℝ → ℝ → ℝ → ℝ → ℝ} {u : ℤ → ℤ → ℝ} {M N : ℕ} {n m : ℤ}
    (hd : HasDerivAt
      (fun ε ↦ rectGridAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) M N)
      (discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m) 0) :
    HasDerivAt
      (fun ε ↦ rectGridAction L (fun i j ↦ u i j + ε * siteBump2D n m i j) M N) 0 0 ↔
      discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m = 0 :=
  ⟨fun h0 ↦ hd.unique h0, fun h0 ↦ h0 ▸ hd⟩

end RectGridAction

/-! ### Invariance under discrete total divergences -/

section TotalDivergence

/-- Horizontal discrete total-divergence quad Lagrangian `a(x₁₀, x₁₁) - a(x₀₀, x₀₁)`. -/
@[expose] def totalDivQuadP (a : ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ := a x₁₀ x₁₁ - a x₀₀ x₀₁

theorem totalDivQuadP_def (a : ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    totalDivQuadP a x₀₀ x₁₀ x₀₁ x₁₁ = a x₁₀ x₁₁ - a x₀₀ x₀₁ := rfl

@[grind =] theorem totalDivQuadP_apply (a : ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    totalDivQuadP a x₀₀ x₁₀ x₀₁ x₁₁ = a x₁₀ x₁₁ - a x₀₀ x₀₁ := rfl

/-- Vertical discrete total-divergence quad Lagrangian `b(x₀₁, x₁₁) - b(x₀₀, x₁₀)`. -/
@[expose] def totalDivQuadQ (b : ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ := b x₀₁ x₁₁ - b x₀₀ x₁₀

theorem totalDivQuadQ_def (b : ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    totalDivQuadQ b x₀₀ x₁₀ x₀₁ x₁₁ = b x₀₁ x₁₁ - b x₀₀ x₁₀ := rfl

@[grind =] theorem totalDivQuadQ_apply (b : ℝ → ℝ → ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    totalDivQuadQ b x₀₀ x₁₀ x₀₁ x₁₁ = b x₀₁ x₁₁ - b x₀₀ x₁₀ := rfl

theorem quadPatchAction_totalDivQuadP_siteBump2D (a : ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) (ε : ℝ) :
    quadPatchAction (totalDivQuadP a) (fun i j ↦ u i j + ε * siteBump2D n m i j) n m =
      quadPatchAction (totalDivQuadP a) u n m := by
  simp only [siteBump2D_apply, mul_ite, mul_one, mul_zero, quadPatchAction_apply,
    quadEval2D_apply, and_self, ↓reduceIte, add_eq_left, one_ne_zero, and_true, add_zero,
    and_false, totalDivQuadP_apply, sub_eq_self, sub_add_cancel, sub_add_sub_cancel]; ring

theorem quadPatchAction_totalDivQuadQ_siteBump2D (b : ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) (ε : ℝ) :
    quadPatchAction (totalDivQuadQ b) (fun i j ↦ u i j + ε * siteBump2D n m i j) n m =
      quadPatchAction (totalDivQuadQ b) u n m := by
  simp only [siteBump2D_apply, mul_ite, mul_one, mul_zero, quadPatchAction_apply,
    quadEval2D_apply, and_self, ↓reduceIte, add_eq_left, one_ne_zero, and_true, add_zero,
    and_false, totalDivQuadQ_apply, sub_eq_self, sub_add_cancel]; ring

/-- Fréchet derivative of `totalDivQuadP a` when `a : ℝ × ℝ → ℝ` is Fréchet differentiable at
`(x₀₀, x₀₁)` and `(x₁₀, x₁₁)`. -/
theorem hasFDerivAt_totalDivQuadP {a : ℝ → ℝ → ℝ} {da₀ da₁ : ℝ → ℝ → ℝ} {x₀₀ x₁₀ x₀₁ x₁₁ : ℝ}
    (ha0 : HasFDerivAt (fun q : ℝ × ℝ ↦ a q.1 q.2)
      ((da₀ x₀₀ x₀₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (da₁ x₀₀ x₀₁) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀₀, x₀₁))
    (ha1 : HasFDerivAt (fun q : ℝ × ℝ ↦ a q.1 q.2)
      ((da₀ x₁₀ x₁₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (da₁ x₁₀ x₁₁) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₁₀, x₁₁)) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ totalDivQuadP a p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear (-da₀ x₀₀ x₀₁) (da₀ x₁₀ x₁₁) (-da₁ x₀₀ x₀₁) (da₁ x₁₀ x₁₁))
      (x₀₀, x₁₀, x₀₁, x₁₁) := by
  let x : ℝ × ℝ × ℝ × ℝ := (x₀₀, x₁₀, x₀₁, x₁₁)
  refine ((ha1.comp x ((hasFDerivAt_quad1 x).prodMk (hasFDerivAt_quad3 x))).sub
    (ha0.comp x ((hasFDerivAt_quad0 x).prodMk (hasFDerivAt_quad2 x)))).congr_fderiv ?_
  ext <;> simp

/-- Fréchet derivative of `totalDivQuadQ b` when `b : ℝ × ℝ → ℝ` is Fréchet differentiable at
`(x₀₀, x₁₀)` and `(x₀₁, x₁₁)`. -/
theorem hasFDerivAt_totalDivQuadQ {b : ℝ → ℝ → ℝ} {db₀ db₁ : ℝ → ℝ → ℝ} {x₀₀ x₁₀ x₀₁ x₁₁ : ℝ}
    (hb0 : HasFDerivAt (fun q : ℝ × ℝ ↦ b q.1 q.2)
      ((db₀ x₀₀ x₁₀) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (db₁ x₀₀ x₁₀) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀₀, x₁₀))
    (hb1 : HasFDerivAt (fun q : ℝ × ℝ ↦ b q.1 q.2)
      ((db₀ x₀₁ x₁₁) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (db₁ x₀₁ x₁₁) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x₀₁, x₁₁)) :
    HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ totalDivQuadQ b p.1 p.2.1 p.2.2.1 p.2.2.2)
      (quadFDerivLinear (-db₀ x₀₀ x₁₀) (-db₁ x₀₀ x₁₀) (db₀ x₀₁ x₁₁) (db₁ x₀₁ x₁₁))
      (x₀₀, x₁₀, x₀₁, x₁₁) := by
  let x : ℝ × ℝ × ℝ × ℝ := (x₀₀, x₁₀, x₀₁, x₁₁)
  refine ((hb1.comp x ((hasFDerivAt_quad2 x).prodMk (hasFDerivAt_quad3 x))).sub
    (hb0.comp x ((hasFDerivAt_quad0 x).prodMk (hasFDerivAt_quad1 x)))).congr_fderiv ?_
  ext <;> simp

/-- **Invariance under horizontal discrete total divergences**: the discrete Euler--Lagrange
operator of a horizontal total divergence `fwdDiff2P (fun i j ↦ a (u i j) (u i (j + 1)))`
vanishes identically for every configuration `u : ℤ → ℤ → ℝ` and site `(n, m)`. -/
theorem discreteEulerLagrange_fwdDiff2P_eq_zero (da₀ da₁ : ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteEulerLagrange
      (fun x₀₀ _ x₀₁ _ ↦ -da₀ x₀₀ x₀₁) (fun _ x₁₀ _ x₁₁ ↦ da₀ x₁₀ x₁₁)
      (fun x₀₀ _ x₀₁ _ ↦ -da₁ x₀₀ x₀₁) (fun _ x₁₀ _ x₁₁ ↦ da₁ x₁₀ x₁₁) u n m = 0 := by
  simp only [discreteEulerLagrange_apply, quadEval2D_apply]
  rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega]; ring

/-- **Invariance under vertical discrete total divergences**: the discrete Euler--Lagrange
operator of a vertical total divergence `fwdDiff2Q (fun i j ↦ b (u i j) (u (i + 1) j))`
vanishes identically for every configuration `u : ℤ → ℤ → ℝ` and site `(n, m)`. -/
theorem discreteEulerLagrange_fwdDiff2Q_eq_zero (db₀ db₁ : ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteEulerLagrange
      (fun x₀₀ x₁₀ _ _ ↦ -db₀ x₀₀ x₁₀) (fun x₀₀ x₁₀ _ _ ↦ -db₁ x₀₀ x₁₀)
      (fun _ _ x₀₁ x₁₁ ↦ db₀ x₀₁ x₁₁) (fun _ _ x₀₁ x₁₁ ↦ db₁ x₀₁ x₁₁) u n m = 0 := by
  simp only [discreteEulerLagrange_apply, quadEval2D_apply]
  rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega]; ring

/-- **Gauge invariance of the discrete Euler--Lagrange equation**: adding a discrete total
divergence `fwdDiff2P A + fwdDiff2Q B` leaves `discreteEulerLagrange` identically unchanged. -/
theorem discreteEulerLagrange_add_totalDiv
    (dL₀ dL₁ dL₂ dL₃ : ℝ → ℝ → ℝ → ℝ → ℝ) (da₀ da₁ db₀ db₁ : ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℝ) (n m : ℤ) :
    discreteEulerLagrange
        (fun x₀₀ x₁₀ x₀₁ x₁₁ ↦ dL₀ x₀₀ x₁₀ x₀₁ x₁₁ - da₀ x₀₀ x₀₁ - db₀ x₀₀ x₁₀)
        (fun x₀₀ x₁₀ x₀₁ x₁₁ ↦ dL₁ x₀₀ x₁₀ x₀₁ x₁₁ + da₀ x₁₀ x₁₁ - db₁ x₀₀ x₁₀)
        (fun x₀₀ x₁₀ x₀₁ x₁₁ ↦ dL₂ x₀₀ x₁₀ x₀₁ x₁₁ - da₁ x₀₀ x₀₁ + db₀ x₀₁ x₁₁)
        (fun x₀₀ x₁₀ x₀₁ x₁₁ ↦ dL₃ x₀₀ x₁₀ x₀₁ x₁₁ + da₁ x₁₀ x₁₁ + db₁ x₀₁ x₁₁) u n m =
      discreteEulerLagrange dL₀ dL₁ dL₂ dL₃ u n m := by
  simp only [discreteEulerLagrange_apply, quadEval2D_apply]
  rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega]; ring

end TotalDivergence

/-! ### 3D multiform cube actions, corner Euler--Lagrange equations, and surface invariance -/

section MultiformCube3D

/-- Evaluate an 8-variable cube function `C` on the elementary unit 3-cube anchored at `(l, m, n)`
in canonical corner order `(u₀₀₀, u₁₀₀, u₀₁₀, u₀₀₁, u₁₁₀, u₀₁₁, u₁₀₁, u₁₁₁)`. -/
@[expose] def cubeEval3D (C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) : ℝ :=
  C (u l m n) (u (l + 1) m n) (u l (m + 1) n) (u l m (n + 1))
    (u (l + 1) (m + 1) n) (u l (m + 1) (n + 1)) (u (l + 1) m (n + 1))
    (u (l + 1) (m + 1) (n + 1))

theorem cubeEval3D_def (C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeEval3D C u l m n =
      C (u l m n) (u (l + 1) m n) (u l (m + 1) n) (u l m (n + 1))
        (u (l + 1) (m + 1) n) (u l (m + 1) (n + 1)) (u (l + 1) m (n + 1))
        (u (l + 1) (m + 1) (n + 1)) := rfl

@[grind =] theorem cubeEval3D_apply (C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeEval3D C u l m n =
      C (u l m n) (u (l + 1) m n) (u l (m + 1) n) (u l m (n + 1))
        (u (l + 1) (m + 1) n) (u l (m + 1) (n + 1)) (u (l + 1) m (n + 1))
        (u (l + 1) (m + 1) (n + 1)) := rfl

/-- Elementary 3D multiform cube action assembled from three plane quad Lagrangians
`(Lqr, Lrp, Lpq)` via `cubeBoxAction`. -/
@[expose] def cubeBoxAction3D (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) : ℝ :=
  cubeBoxAction
    (fun x y z ↦ Lqr (u x y z) (u x (y + 1) z) (u x y (z + 1)) (u x (y + 1) (z + 1)))
    (fun x y z ↦ Lrp (u x y z) (u x y (z + 1)) (u (x + 1) y z) (u (x + 1) y (z + 1)))
    (fun x y z ↦ Lpq (u x y z) (u (x + 1) y z) (u x (y + 1) z) (u (x + 1) (y + 1) z))
    l m n

theorem cubeBoxAction3D_def (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeBoxAction3D Lqr Lrp Lpq u l m n =
      cubeBoxAction
        (fun x y z ↦ Lqr (u x y z) (u x (y + 1) z) (u x y (z + 1)) (u x (y + 1) (z + 1)))
        (fun x y z ↦ Lrp (u x y z) (u x y (z + 1)) (u (x + 1) y z) (u (x + 1) y (z + 1)))
        (fun x y z ↦ Lpq (u x y z) (u (x + 1) y z) (u x (y + 1) z) (u (x + 1) (y + 1) z))
        l m n := rfl

/-- The 8-variable cube action function `S(x₀₀₀, x₁₀₀, x₀₁₀, x₀₀₁, x₁₁₀, x₀₁₁, x₁₀₁, x₁₁₁)`
associated with a triple `(Lqr, Lrp, Lpq)` of plane quad Lagrangians. -/
@[expose] def cubeActionFn (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x₀₀₀ x₁₀₀ x₀₁₀ x₀₀₁ x₁₁₀ x₀₁₁ x₁₀₁ x₁₁₁ : ℝ) : ℝ :=
  (Lqr x₁₀₀ x₁₁₀ x₁₀₁ x₁₁₁ - Lqr x₀₀₀ x₀₁₀ x₀₀₁ x₀₁₁) +
    (Lrp x₀₁₀ x₀₁₁ x₁₁₀ x₁₁₁ - Lrp x₀₀₀ x₀₀₁ x₁₀₀ x₁₀₁) +
    (Lpq x₀₀₁ x₁₀₁ x₀₁₁ x₁₁₁ - Lpq x₀₀₀ x₁₀₀ x₀₁₀ x₁₁₀)

@[grind =] theorem cubeActionFn_apply (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (x₀₀₀ x₁₀₀ x₀₁₀ x₀₀₁ x₁₁₀ x₀₁₁ x₁₀₁ x₁₁₁ : ℝ) :
    cubeActionFn Lqr Lrp Lpq x₀₀₀ x₁₀₀ x₀₁₀ x₀₀₁ x₁₁₀ x₀₁₁ x₁₀₁ x₁₁₁ =
      (Lqr x₁₀₀ x₁₁₀ x₁₀₁ x₁₁₁ - Lqr x₀₀₀ x₀₁₀ x₀₀₁ x₀₁₁) +
        (Lrp x₀₁₀ x₀₁₁ x₁₁₀ x₁₁₁ - Lrp x₀₀₀ x₀₀₁ x₁₀₀ x₁₀₁) +
        (Lpq x₀₀₁ x₁₀₁ x₀₁₁ x₁₁₁ - Lpq x₀₀₀ x₁₀₀ x₀₁₀ x₁₁₀) := rfl

@[grind =] theorem cubeBoxAction3D_eq_cubeEval3D (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeBoxAction3D Lqr Lrp Lpq u l m n = cubeEval3D (cubeActionFn Lqr Lrp Lpq) u l m n := rfl

/-- Unit Kronecker impulse supported at lattice site `(l, m, n) : ℤ × ℤ × ℤ`. -/
@[expose] def siteBump3D (l m n : ℤ) : ℤ → ℤ → ℤ → ℝ :=
  fun x y z ↦ if x = l ∧ y = m ∧ z = n then 1 else 0

@[grind =] theorem siteBump3D_apply (l m n x y z : ℤ) :
    siteBump3D l m n x y z = if x = l ∧ y = m ∧ z = n then 1 else 0 := rfl

/-- Lattice offset `(dl, dm, dn) ∈ {0, 1}^3` of each of the 8 vertices `k : Fin 8`. -/
@[expose] def cubeCornerOffset : Fin 8 → ℤ × ℤ × ℤ
  | ⟨0, _⟩ => (0, 0, 0) | ⟨1, _⟩ => (1, 0, 0) | ⟨2, _⟩ => (0, 1, 0) | ⟨3, _⟩ => (0, 0, 1)
  | ⟨4, _⟩ => (1, 1, 0) | ⟨5, _⟩ => (0, 1, 1) | ⟨6, _⟩ => (1, 0, 1) | ⟨7, _⟩ => (1, 1, 1)

@[simp] theorem cubeCornerOffset_zero : cubeCornerOffset 0 = (0, 0, 0) := rfl

@[simp] theorem cubeCornerOffset_one : cubeCornerOffset 1 = (1, 0, 0) := rfl

@[simp] theorem cubeCornerOffset_two : cubeCornerOffset 2 = (0, 1, 0) := rfl

@[simp] theorem cubeCornerOffset_three : cubeCornerOffset 3 = (0, 0, 1) := rfl

@[simp] theorem cubeCornerOffset_four : cubeCornerOffset 4 = (1, 1, 0) := rfl

@[simp] theorem cubeCornerOffset_five : cubeCornerOffset 5 = (0, 1, 1) := rfl

@[simp] theorem cubeCornerOffset_six : cubeCornerOffset 6 = (1, 0, 1) := rfl

@[simp] theorem cubeCornerOffset_seven : cubeCornerOffset 7 = (1, 1, 1) := rfl

/-- Extract the 8 corner values of `u : ℤ → ℤ → ℤ → ℝ` on the elementary cube `(l, m, n)`. -/
@[expose] def cubeVec3D (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) : Fin 8 → ℝ :=
  fun k ↦ let off := cubeCornerOffset k; u (l + off.1) (m + off.2.1) (n + off.2.2)

@[grind =] theorem cubeVec3D_apply (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) (k : Fin 8) :
    cubeVec3D u l m n k =
      u (l + (cubeCornerOffset k).1) (m + (cubeCornerOffset k).2.1)
        (n + (cubeCornerOffset k).2.2) := rfl

theorem cubeVec3D_zero (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeVec3D u l m n 0 = u l m n := by
  simp only [cubeVec3D_apply, cubeCornerOffset_zero, add_zero]

theorem cubeVec3D_one (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeVec3D u l m n 1 = u (l + 1) m n := by
  simp only [cubeVec3D_apply, cubeCornerOffset_one, add_zero]

theorem cubeVec3D_two (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeVec3D u l m n 2 = u l (m + 1) n := by
  simp only [cubeVec3D_apply, cubeCornerOffset_two, add_zero]

theorem cubeVec3D_three (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeVec3D u l m n 3 = u l m (n + 1) := by
  simp only [cubeVec3D_apply, cubeCornerOffset_three, add_zero]

theorem cubeVec3D_four (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeVec3D u l m n 4 = u (l + 1) (m + 1) n := by
  simp only [cubeVec3D_apply, cubeCornerOffset_four, add_zero]

theorem cubeVec3D_five (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeVec3D u l m n 5 = u l (m + 1) (n + 1) := by
  simp only [cubeVec3D_apply, cubeCornerOffset_five, add_zero]

theorem cubeVec3D_six (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeVec3D u l m n 6 = u (l + 1) m (n + 1) := by
  simp only [cubeVec3D_apply, cubeCornerOffset_six, add_zero]

theorem cubeVec3D_seven (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeVec3D u l m n 7 = u (l + 1) (m + 1) (n + 1) := by
  simp only [cubeVec3D_apply, cubeCornerOffset_seven]

/-- Uncurry an 8-argument function `ℝ → ... → ℝ` into a function on `Fin 8 → ℝ`. -/
@[expose] def ofCubeVec8 (C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) : (Fin 8 → ℝ) → ℝ :=
  fun v ↦ C (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7)

@[grind =] theorem ofCubeVec8_apply (C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (v : Fin 8 → ℝ) :
    ofCubeVec8 C v = C (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := rfl

theorem cubeEval3D_eq_ofCubeVec8 (C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeEval3D C u l m n = ofCubeVec8 C (cubeVec3D u l m n) := by
  simp only [cubeEval3D, ofCubeVec8, cubeVec3D_zero, cubeVec3D_one, cubeVec3D_two, cubeVec3D_three,
    cubeVec3D_four, cubeVec3D_five, cubeVec3D_six, cubeVec3D_seven]

private theorem cubeCornerOffset_injective : Function.Injective cubeCornerOffset := by
  intro j k hjk; fin_cases j <;> fin_cases k <;> simp_all

theorem cubeVec3D_siteBump3D (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) (k : Fin 8) (ε : ℝ) :
    cubeVec3D
        (fun x y z ↦ u x y z + ε * siteBump3D (l + (cubeCornerOffset k).1)
          (m + (cubeCornerOffset k).2.1) (n + (cubeCornerOffset k).2.2) x y z)
        l m n =
      cubeVec3D u l m n + ε • Pi.single k (1 : ℝ) := by
  ext j
  simp only [cubeVec3D, siteBump3D_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · have hoff := fun h ↦ hjk (cubeCornerOffset_injective h)
    have hne : ¬(l + (cubeCornerOffset j).1 = l + (cubeCornerOffset k).1 ∧
        m + (cubeCornerOffset j).2.1 = m + (cubeCornerOffset k).2.1 ∧
        n + (cubeCornerOffset j).2.2 = n + (cubeCornerOffset k).2.2) := by
      rintro ⟨h1, h2, h3⟩; apply hoff; ext <;> omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; simp [hjk]

/-- **Corner Euler--Lagrange derivative for an arbitrary 8-variable cube action**: perturbing vertex
`k : Fin 8` of the elementary cube `(l, m, n)` by `ε * siteBump3D` differentiates at `ε = 0` to
the `k`-th partial derivative `c' (Pi.single k 1)`. -/
theorem hasDerivAt_cubeEval3D_corner
    (C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ)
    {c' : (Fin 8 → ℝ) →L[ℝ] ℝ}
    (hC : HasFDerivAt (ofCubeVec8 C) c' (cubeVec3D u l m n)) (k : Fin 8) :
    HasDerivAt
      (fun ε : ℝ ↦ cubeEval3D C
        (fun x y z ↦ u x y z + ε * siteBump3D (l + (cubeCornerOffset k).1)
          (m + (cubeCornerOffset k).2.1) (n + (cubeCornerOffset k).2.2) x y z)
        l m n)
      (c' (Pi.single k 1)) 0 := by
  have hline := ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single k (1 : ℝ))).const_add
    (cubeVec3D u l m n)
  have hC' : HasFDerivAt (ofCubeVec8 C) c'
      (cubeVec3D u l m n + id (0 : ℝ) • Pi.single k (1 : ℝ)) := by simpa using hC
  have hcomp : HasDerivAt
      ((ofCubeVec8 C) ∘ fun x : ℝ ↦ cubeVec3D u l m n + id x • Pi.single k (1 : ℝ))
      (c' (Pi.single k 1)) (0 : ℝ) :=
    (hC'.comp_hasDerivAt (0 : ℝ) hline).congr_deriv (by simp)
  have hfn : (fun ε : ℝ ↦ cubeEval3D C
      (fun x y z ↦ u x y z + ε * siteBump3D (l + (cubeCornerOffset k).1)
        (m + (cubeCornerOffset k).2.1) (n + (cubeCornerOffset k).2.2) x y z) l m n) =
      ((ofCubeVec8 C) ∘ fun x : ℝ ↦ cubeVec3D u l m n + id x • Pi.single k (1 : ℝ)) := by
    ext ε; rw [cubeEval3D_eq_ofCubeVec8, cubeVec3D_siteBump3D]; rfl
  exact hfn ▸ hcomp

/-- Continuous linear projection selecting four corners `(i₀, i₁, i₂, i₃)` from `Fin 8 → ℝ`. -/
@[expose] def quadProj3D (i₀ i₁ i₂ i₃ : Fin 8) : (Fin 8 → ℝ) →L[ℝ] ℝ × ℝ × ℝ × ℝ where
  toFun v := (v i₀, v i₁, v i₂, v i₃)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by fun_prop

@[simp, grind =] theorem quadProj3D_apply (i₀ i₁ i₂ i₃ : Fin 8) (v : Fin 8 → ℝ) :
    quadProj3D i₀ i₁ i₂ i₃ v = (v i₀, v i₁, v i₂, v i₃) := rfl

/-- Fréchet derivative of `ofCubeVec8 (cubeActionFn Lqr Lrp Lpq)` at `v : Fin 8 → ℝ` assembled
from the Fréchet derivatives of `Lqr`, `Lrp`, and `Lpq` on the six faces of the 3-cube. -/
theorem hasFDerivAt_cubeActionFn {Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ} {v : Fin 8 → ℝ}
    {dqr₀ dqr₁ drp₀ drp₁ dpq₀ dpq₁ : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ}
    (hqr₀ : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ Lqr p.1 p.2.1 p.2.2.1 p.2.2.2)
      dqr₀ (v 0, v 2, v 3, v 5))
    (hqr₁ : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ Lqr p.1 p.2.1 p.2.2.1 p.2.2.2)
      dqr₁ (v 1, v 4, v 6, v 7))
    (hrp₀ : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ Lrp p.1 p.2.1 p.2.2.1 p.2.2.2)
      drp₀ (v 0, v 3, v 1, v 6))
    (hrp₁ : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ Lrp p.1 p.2.1 p.2.2.1 p.2.2.2)
      drp₁ (v 2, v 5, v 4, v 7))
    (hpq₀ : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ Lpq p.1 p.2.1 p.2.2.1 p.2.2.2)
      dpq₀ (v 0, v 1, v 2, v 4))
    (hpq₁ : HasFDerivAt (fun p : ℝ × ℝ × ℝ × ℝ ↦ Lpq p.1 p.2.1 p.2.2.1 p.2.2.2)
      dpq₁ (v 3, v 6, v 5, v 7)) :
    HasFDerivAt (ofCubeVec8 (cubeActionFn Lqr Lrp Lpq))
      ((dqr₁.comp (quadProj3D 1 4 6 7) - dqr₀.comp (quadProj3D 0 2 3 5)) +
        (drp₁.comp (quadProj3D 2 5 4 7) - drp₀.comp (quadProj3D 0 3 1 6)) +
        (dpq₁.comp (quadProj3D 3 6 5 7) - dpq₀.comp (quadProj3D 0 1 2 4))) v :=
  ((hqr₁.comp v (quadProj3D 1 4 6 7).hasFDerivAt).sub
    (hqr₀.comp v (quadProj3D 0 2 3 5).hasFDerivAt)).add
    ((hrp₁.comp v (quadProj3D 2 5 4 7).hasFDerivAt).sub
      (hrp₀.comp v (quadProj3D 0 3 1 6).hasFDerivAt)) |>.add
    ((hpq₁.comp v (quadProj3D 3 6 5 7).hasFDerivAt).sub
      (hpq₀.comp v (quadProj3D 0 1 2 4).hasFDerivAt))

/-- **Corner Euler--Lagrange criticality theorem for `cubeBoxAction3D`**: perturbing any of the
8 vertices `k : Fin 8` of the elementary cube `(l, m, n)` by `ε * siteBump3D` differentiates at
`ε = 0` to the `k`-th partial derivative of `cubeActionFn Lqr Lrp Lpq`. -/
theorem hasDerivAt_cubeBoxAction3D_corner
    (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ)
    {c' : (Fin 8 → ℝ) →L[ℝ] ℝ}
    (hS : HasFDerivAt (ofCubeVec8 (cubeActionFn Lqr Lrp Lpq)) c' (cubeVec3D u l m n))
    (k : Fin 8) :
    HasDerivAt
      (fun ε : ℝ ↦ cubeBoxAction3D Lqr Lrp Lpq
        (fun x y z ↦ u x y z + ε * siteBump3D (l + (cubeCornerOffset k).1)
          (m + (cubeCornerOffset k).2.1) (n + (cubeCornerOffset k).2.2) x y z)
        l m n)
      (c' (Pi.single k 1)) 0 := by
  simpa only [cubeBoxAction3D_eq_cubeEval3D] using
    hasDerivAt_cubeEval3D_corner (cubeActionFn Lqr Lrp Lpq) u l m n hS k

/-- Skew-symmetric `DiscreteTwoForm 3 ℝ` associated with three plane quad Lagrangians. -/
@[expose] def multiformTwoForm3D (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) : DiscreteTwoForm 3 ℝ :=
  gridTwoForm3D
    (fun x y z ↦ Lqr (u x y z) (u x (y + 1) z) (u x y (z + 1)) (u x (y + 1) (z + 1)))
    (fun x y z ↦ Lrp (u x y z) (u x y (z + 1)) (u (x + 1) y z) (u (x + 1) y (z + 1)))
    (fun x y z ↦ Lpq (u x y z) (u (x + 1) y z) (u x (y + 1) z) (u (x + 1) (y + 1) z))

theorem cubeExteriorDeriv_multiformTwoForm3D (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeExteriorDeriv (multiformTwoForm3D Lqr Lrp Lpq u) 0 1 2 ![l, m, n] =
      cubeBoxAction3D Lqr Lrp Lpq u l m n :=
  cubeExteriorDeriv_gridTwoForm3D_eq_cubeBoxAction _ _ _ l m n

/-- Evaluate `(Lqr, Lrp, Lpq)` on an oriented coordinate plaquette `(l, m, n, dir)` in `ℤ^3`. -/
@[expose] def plaquetteEval3D (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (p : ℤ × ℤ × ℤ × Fin 3) : ℝ :=
  match p.2.2.2 with
  | ⟨0, _⟩ => Lqr (u p.1 p.2.1 p.2.2.1) (u p.1 (p.2.1 + 1) p.2.2.1)
      (u p.1 p.2.1 (p.2.2.1 + 1)) (u p.1 (p.2.1 + 1) (p.2.2.1 + 1))
  | ⟨1, _⟩ => Lrp (u p.1 p.2.1 p.2.2.1) (u p.1 p.2.1 (p.2.2.1 + 1))
      (u (p.1 + 1) p.2.1 p.2.2.1) (u (p.1 + 1) p.2.1 (p.2.2.1 + 1))
  | ⟨2, _⟩ => Lpq (u p.1 p.2.1 p.2.2.1) (u (p.1 + 1) p.2.1 p.2.2.1)
      (u p.1 (p.2.1 + 1) p.2.2.1) (u (p.1 + 1) (p.2.1 + 1) p.2.2.1)

/-- Discrete 2-form surface action on a finitely supported integer-weighted 2-chain `S` in `ℤ^3`. -/
@[expose] def surfaceAction3D (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (S : (ℤ × ℤ × ℤ × Fin 3) →₀ ℤ) : ℝ :=
  S.sum fun p c ↦ (c : ℝ) * plaquetteEval3D Lqr Lrp Lpq u p

theorem surfaceAction3D_add (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (S₁ S₂ : (ℤ × ℤ × ℤ × Fin 3) →₀ ℤ) :
    surfaceAction3D Lqr Lrp Lpq u (S₁ + S₂) =
      surfaceAction3D Lqr Lrp Lpq u S₁ + surfaceAction3D Lqr Lrp Lpq u S₂ := by
  refine Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ c₁ c₂ ↦ ?_); push_cast; ring

theorem surfaceAction3D_sub (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (S₁ S₂ : (ℤ × ℤ × ℤ × Fin 3) →₀ ℤ) :
    surfaceAction3D Lqr Lrp Lpq u (S₁ - S₂) =
      surfaceAction3D Lqr Lrp Lpq u S₁ - surfaceAction3D Lqr Lrp Lpq u S₂ := by
  refine Finsupp.sum_sub_index (fun _ c₁ c₂ ↦ ?_); push_cast; ring

theorem surfaceAction3D_single (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (p : ℤ × ℤ × ℤ × Fin 3) (c : ℤ) :
    surfaceAction3D Lqr Lrp Lpq u (Finsupp.single p c) =
      (c : ℝ) * plaquetteEval3D Lqr Lrp Lpq u p :=
  Finsupp.sum_single_index (by simp)

/-- Oriented boundary 2-chain `∂C(l, m, n)` of the elementary 3-cube anchored at `(l, m, n)`. -/
@[expose] noncomputable def cubeBoundaryChain3D (l m n : ℤ) : (ℤ × ℤ × ℤ × Fin 3) →₀ ℤ :=
  (Finsupp.single (l + 1, m, n, 0) 1 - Finsupp.single (l, m, n, 0) 1) +
    (Finsupp.single (l, m + 1, n, 1) 1 - Finsupp.single (l, m, n, 1) 1) +
    (Finsupp.single (l, m, n + 1, 2) 1 - Finsupp.single (l, m, n, 2) 1)

theorem surfaceAction3D_cubeBoundaryChain3D (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    surfaceAction3D Lqr Lrp Lpq u (cubeBoundaryChain3D l m n) =
      cubeBoxAction3D Lqr Lrp Lpq u l m n := by
  rw [cubeBoundaryChain3D, surfaceAction3D_add, surfaceAction3D_add, surfaceAction3D_sub,
    surfaceAction3D_sub, surfaceAction3D_sub]
  simp only [surfaceAction3D_single, Int.cast_one, one_mul]
  rfl

/-- **Surface deformation invariance under 3-cube closure**: if
`cubeBoxAction3D Lqr Lrp Lpq u l m n` vanishes, deforming any 2-chain `S` to `S'` across the
elementary cube `(l, m, n)` leaves the 2-form surface action unchanged. -/
theorem surfaceAction3D_eq_of_cubeFlip (Lqr Lrp Lpq : ℝ → ℝ → ℝ → ℝ → ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) {S S' : (ℤ × ℤ × ℤ × Fin 3) →₀ ℤ}
    (hflip : S' - S = cubeBoundaryChain3D l m n)
    (hclosed : cubeBoxAction3D Lqr Lrp Lpq u l m n = 0) :
    surfaceAction3D Lqr Lrp Lpq u S' = surfaceAction3D Lqr Lrp Lpq u S := by
  have hsub : surfaceAction3D Lqr Lrp Lpq u S' - surfaceAction3D Lqr Lrp Lpq u S = 0 := by
    rw [← surfaceAction3D_sub, hflip, surfaceAction3D_cubeBoundaryChain3D, hclosed]
  exact sub_eq_zero.mp hsub

end MultiformCube3D

/-! ### Double-zero variational principle -/

section DoubleZero

/-- **Double-zero variational theorem (`O(‖x - x₀‖)` form)**: if `F` is Fréchet differentiable at
`x₀` with `F x₀ = 0` and `Λ = O(‖x - x₀‖)` near `x₀`, then `F x₀ * Λ x₀ = 0` and `x ↦ F x * Λ x`
is Fréchet differentiable at `x₀` with derivative `0`. -/
theorem isDoubleZeroCritical_of_bigO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F Λ : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E}
    (hF : HasFDerivAt F f' x₀) (hF0 : F x₀ = 0) (hΛ : Λ =O[𝓝 x₀] fun x ↦ ‖x - x₀‖) :
    F x₀ * Λ x₀ = 0 ∧ HasFDerivAt (fun x ↦ F x * Λ x) (0 : E →L[ℝ] ℝ) x₀ := by
  have hprod0 : F x₀ * Λ x₀ = 0 := by rw [hF0, zero_mul]
  have hF_bigO : F =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ := by simpa [hF0] using hF.isBigO_sub.norm_right
  have hmul : (fun x ↦ F x * Λ x) =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ ^ 2 := by
    simpa [sq] using hF_bigO.mul hΛ
  exact ⟨hprod0, hmul.hasFDerivAt (by norm_num : 1 < 2)⟩

/-- **Double-zero variational theorem (continuous-vanishing product form)**: if `F` is Fréchet
differentiable at `x₀` with `F x₀ = 0`, `Λ x₀ = 0`, and `Λ` is continuous at `x₀`, then
`F x₀ * Λ x₀ = 0` and `x ↦ F x * Λ x` has Fréchet derivative `0` at `x₀`. -/
theorem isDoubleZeroCritical_of_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F Λ : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E}
    (hF : HasFDerivAt F f' x₀) (hF0 : F x₀ = 0)
    (hΛ0 : Λ x₀ = 0) (hΛc : ContinuousAt Λ x₀) :
    F x₀ * Λ x₀ = 0 ∧ HasFDerivAt (fun x ↦ F x * Λ x) (0 : E →L[ℝ] ℝ) x₀ := by
  have hprod0 : F x₀ * Λ x₀ = 0 := by rw [hF0, zero_mul]
  have hF_bigO : F =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ := by simpa [hF0] using hF.isBigO_sub.norm_right
  have hΛ_littleO : Λ =o[𝓝 x₀] fun _ : E ↦ (1 : ℝ) := by
    rw [isLittleO_one_iff]; simpa [hΛ0] using hΛc.tendsto
  have hmul : (fun x ↦ F x * Λ x) =o[𝓝 x₀] fun x ↦ ‖x - x₀‖ := by
    simpa using hF_bigO.mul_isLittleO hΛ_littleO
  refine ⟨hprod0, HasFDerivAt.of_isLittleO ?_⟩
  simpa [hprod0] using hmul.norm_right

/-- **Double-zero variational theorem (`Λ = O(F)` form)**: if `F` is Fréchet differentiable at
`x₀` with `F x₀ = 0` and `Λ = O(F)` near `x₀`, then `F x₀ * Λ x₀ = 0` and `x ↦ F x * Λ x` has
Fréchet derivative `0` at `x₀`. -/
theorem isDoubleZeroCritical_of_bound_F {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F Λ : E → ℝ} {f' : E →L[ℝ] ℝ} {x₀ : E}
    (hF : HasFDerivAt F f' x₀) (hF0 : F x₀ = 0) (hΛF : Λ =O[𝓝 x₀] F) :
    F x₀ * Λ x₀ = 0 ∧ HasFDerivAt (fun x ↦ F x * Λ x) (0 : E →L[ℝ] ℝ) x₀ := by
  have hF_bigO : F =O[𝓝 x₀] fun x ↦ ‖x - x₀‖ := by simpa [hF0] using hF.isBigO_sub.norm_right
  exact isDoubleZeroCritical_of_bigO hF hF0 (hΛF.trans hF_bigO)

/-- **Double-zero cube closure and simultaneous 8-corner criticality**: if an 8-variable cube
action `C` factors as `F * Λ` on `Fin 8 → ℝ` near `cubeVec3D u l m n` with `HasFDerivAt F f'`,
`F = 0`, and `Λ = 0` with `ContinuousAt Λ`, then `cubeEval3D C u l m n = 0` and all eight
corner Euler--Lagrange perturbation derivatives vanish simultaneously. -/
theorem cubeClosure_and_cornerCritical_of_doubleZero
    (C : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ)
    {F Λ : (Fin 8 → ℝ) → ℝ} {f' : (Fin 8 → ℝ) →L[ℝ] ℝ}
    (hC : ofCubeVec8 C = fun v ↦ F v * Λ v)
    (hF : HasFDerivAt F f' (cubeVec3D u l m n)) (hF0 : F (cubeVec3D u l m n) = 0)
    (hΛ0 : Λ (cubeVec3D u l m n) = 0) (hΛc : ContinuousAt Λ (cubeVec3D u l m n)) :
    cubeEval3D C u l m n = 0 ∧ ∀ k : Fin 8,
      HasDerivAt (fun ε : ℝ ↦ cubeEval3D C
        (fun x y z ↦ u x y z + ε * siteBump3D (l + (cubeCornerOffset k).1)
          (m + (cubeCornerOffset k).2.1) (n + (cubeCornerOffset k).2.2) x y z)
        l m n) 0 0 := by
  rcases isDoubleZeroCritical_of_product hF hF0 hΛ0 hΛc with ⟨hval, hderiv⟩
  have hC_apply : ∀ v, F v * Λ v = ofCubeVec8 C v := fun v ↦ (congrFun hC v).symm
  have hC_fn : (fun x ↦ F x * Λ x) = ofCubeVec8 C := hC.symm
  rw [hC_apply] at hval
  rw [hC_fn] at hderiv
  refine ⟨?_, fun k ↦ ?_⟩
  · rw [cubeEval3D_eq_ofCubeVec8]; exact hval
  · simpa using hasDerivAt_cubeEval3D_corner C u l m n hderiv k

end DoubleZero

/-! ### Concrete non-degenerate multiform witnesses -/

section Witnesses

/-- Discrete wave quad Lagrangian `(p - q) * (x₀₁ - x₁₀)^2`. -/
@[expose] def waveQuadLagrangian (p q : ℝ) (_x₀₀ x₁₀ x₀₁ _x₁₁ : ℝ) : ℝ :=
  (p - q) * (x₀₁ - x₁₀) ^ 2

@[grind =] theorem waveQuadLagrangian_apply (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    waveQuadLagrangian p q x₀₀ x₁₀ x₀₁ x₁₁ = (p - q) * (x₀₁ - x₁₀) ^ 2 := rfl

theorem waveQuadLagrangian_skew (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    waveQuadLagrangian q p x₀₀ x₀₁ x₁₀ x₁₁ = -waveQuadLagrangian p q x₀₀ x₁₀ x₀₁ x₁₁ := by
  simp only [waveQuadLagrangian_apply]; ring

theorem discreteEulerLagrange_waveQuadLagrangian_eq_zero (p q : ℝ) (f : ℤ → ℝ) (n m : ℤ) :
    discreteEulerLagrange
      (fun _ _ _ _ ↦ 0)
      (fun _ x₁₀ x₀₁ _ ↦ -2 * (p - q) * (x₀₁ - x₁₀))
      (fun _ x₁₀ x₀₁ _ ↦ 2 * (p - q) * (x₀₁ - x₁₀))
      (fun _ _ _ _ ↦ 0)
      (fun i j ↦ f (i + j)) n m = 0 := by
  simp only [discreteEulerLagrange_apply, quadEval2D_apply]
  rw [show n - 1 + (m + 1) = n + m by omega, show n - 1 + 1 + m = n + m by omega,
    show n + (m - 1 + 1) = n + m by omega, show n + 1 + (m - 1) = n + m by omega]
  ring

theorem cubeBoxAction3D_waveQuadLagrangian_eq_zero (p q r : ℝ) (f : ℤ → ℝ) (l m n : ℤ) :
    cubeBoxAction3D (waveQuadLagrangian q r) (waveQuadLagrangian r p)
      (waveQuadLagrangian p q) (fun x y z ↦ f (x + y + z)) l m n = 0 := by
  simp only [cubeBoxAction3D_eq_cubeEval3D, cubeEval3D_apply, cubeActionFn_apply,
    waveQuadLagrangian_apply]
  rw [show l + 1 + m + (n + 1) = l + 1 + (m + 1) + n by omega,
    show l + m + (n + 1) = l + (m + 1) + n by omega,
    show l + (m + 1) + (n + 1) = l + 1 + (m + 1) + n by omega,
    show l + 1 + m + n = l + (m + 1) + n by omega]
  ring

/-- Exact linear discrete-wave 2-form `(q - p) * (x₀₀ + x₁₁ - x₁₀ - x₀₁)` whose 3D multiform
cube action vanishes identically on all lattice fields `u : ℤ → ℤ → ℤ → ℝ`. -/
@[expose] def exactWaveQuadLagrangian (p q : ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  (q - p) * (x₀₀ + x₁₁ - x₁₀ - x₀₁)

theorem cubeBoxAction3D_exactWaveQuadLagrangian_eq_zero (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeBoxAction3D (exactWaveQuadLagrangian q r) (exactWaveQuadLagrangian r p)
      (exactWaveQuadLagrangian p q) u l m n = 0 := by
  simp only [cubeBoxAction3D_eq_cubeEval3D, cubeEval3D_apply, cubeActionFn_apply,
    exactWaveQuadLagrangian]
  ring

/-- Quadratic discrete-wave multiform `(1 / 2) * (p - q) * (x₀₀ + x₁₁ - x₁₀ - x₀₁)^2`
exhibiting a global double-zero factorization of its 3D multiform cube action. -/
@[expose] noncomputable def doubleZeroWaveQuadLagrangian (p q : ℝ)
    (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (p - q) * (x₀₀ + x₁₁ - x₁₀ - x₀₁) ^ 2

/-- Global double-zero factorization `(□ L^{wave})_{pqr}[u] = (Δ_p Δ_q Δ_r u) * Λ_{pqr}[u]`. -/
theorem cubeBoxAction3D_doubleZeroWaveQuadLagrangian_eq_mul (p q r : ℝ)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ) :
    cubeBoxAction3D (doubleZeroWaveQuadLagrangian q r) (doubleZeroWaveQuadLagrangian r p)
        (doubleZeroWaveQuadLagrangian p q) u l m n =
      fwdDiff3P (fwdDiff3Q (fwdDiff3R u)) l m n *
        ((q - r) * fwdDiff3Q (fwdDiff3R u) l m n +
          (r - p) * fwdDiff3R (fwdDiff3P u) l m n +
          (p - q) * fwdDiff3P (fwdDiff3Q u) l m n) := by
  simp only [cubeBoxAction3D_eq_cubeEval3D, cubeEval3D_apply, cubeActionFn_apply,
    doubleZeroWaveQuadLagrangian, fwdDiff3P_apply, fwdDiff3Q_apply, fwdDiff3R_apply,
    shift3P_apply, shift3Q_apply, shift3R_apply]
  ring

/-- Non-degenerate non-bilinear witness `u(x, y, z) = x y - y z` with `(p, q, r) = (1, 2, 3)`. -/
private theorem doubleZeroWave_nonbilinear_witness (l m n : ℤ) :
    let u : ℤ → ℤ → ℤ → ℝ := fun x y z ↦ (x : ℝ) * y - (y : ℝ) * z
    doubleZeroWaveQuadLagrangian 2 3 (u l m n) (u l (m + 1) n) (u l m (n + 1))
      (u l (m + 1) (n + 1)) ≠ 0 ∧
      cubeBoxAction3D (doubleZeroWaveQuadLagrangian 2 3) (doubleZeroWaveQuadLagrangian 3 1)
        (doubleZeroWaveQuadLagrangian 1 2) u l m n = 0 := by
  intro u
  have hface : doubleZeroWaveQuadLagrangian 2 3 (u l m n) (u l (m + 1) n) (u l m (n + 1))
      (u l (m + 1) (n + 1)) = -1 / 2 := by
    simp only [doubleZeroWaveQuadLagrangian, u]; push_cast; ring
  refine ⟨by rw [hface]; norm_num, ?_⟩
  rw [cubeBoxAction3D_doubleZeroWaveQuadLagrangian_eq_mul]
  have hF : fwdDiff3P (fwdDiff3Q (fwdDiff3R u)) l m n = 0 := by
    simp only [fwdDiff3P_apply, fwdDiff3Q_apply, fwdDiff3R_apply,
      shift3P_apply, shift3Q_apply, shift3R_apply, u]
    push_cast; ring
  rw [hF, zero_mul]

/-- Lobb--Nijhoff lattice potential KdV (H1) quad Lagrangian. -/
@[expose] noncomputable def lpKdVQuadLagrangian (p q : ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  (q ^ 2 - p ^ 2) * Real.log (p - q + x₀₁ - x₁₀) +
    x₀₀ * (x₀₁ - x₁₀) + (p - q) * (x₀₀ - x₁₁)

/-- First partial derivative of `lpKdVQuadLagrangian` on `0 < p - q + x₀₁ - x₁₀`. -/
@[expose] def lpKdVD0 (p q : ℝ) (_x₀₀ x₁₀ x₀₁ _x₁₁ : ℝ) : ℝ := x₀₁ - x₁₀ + (p - q)

/-- Second partial derivative of `lpKdVQuadLagrangian` on `0 < p - q + x₀₁ - x₁₀`. -/
@[expose] noncomputable def lpKdVD1 (p q : ℝ) (x₀₀ x₁₀ x₀₁ _x₁₁ : ℝ) : ℝ :=
  -(q ^ 2 - p ^ 2) / (p - q + x₀₁ - x₁₀) - x₀₀

/-- Third partial derivative of `lpKdVQuadLagrangian` on `0 < p - q + x₀₁ - x₁₀`. -/
@[expose] noncomputable def lpKdVD2 (p q : ℝ) (x₀₀ x₁₀ x₀₁ _x₁₁ : ℝ) : ℝ :=
  (q ^ 2 - p ^ 2) / (p - q + x₀₁ - x₁₀) + x₀₀

/-- Fourth partial derivative of `lpKdVQuadLagrangian` on `0 < p - q + x₀₁ - x₁₀`. -/
@[expose] def lpKdVD3 (p q : ℝ) (_x₀₀ _x₁₀ _x₀₁ _x₁₁ : ℝ) : ℝ := -(p - q)

/-- Fréchet differentiability of `lpKdVQuadLagrangian` on the positive domain
`0 < p - q + x₀₁ - x₁₀`. -/
theorem hasFDerivAt_lpKdVQuadLagrangian (p q : ℝ) {x₀₀ x₁₀ x₀₁ x₁₁ : ℝ}
    (hpos : 0 < p - q + x₀₁ - x₁₀) :
    HasFDerivAt
      (fun w : ℝ × ℝ × ℝ × ℝ ↦ lpKdVQuadLagrangian p q w.1 w.2.1 w.2.2.1 w.2.2.2)
      (quadFDerivLinear (lpKdVD0 p q x₀₀ x₁₀ x₀₁ x₁₁) (lpKdVD1 p q x₀₀ x₁₀ x₀₁ x₁₁)
        (lpKdVD2 p q x₀₀ x₁₀ x₀₁ x₁₁) (lpKdVD3 p q x₀₀ x₁₀ x₀₁ x₁₁))
      (x₀₀, x₁₀, x₀₁, x₁₁) := by
  let x : ℝ × ℝ × ℝ × ℝ := (x₀₀, x₁₀, x₀₁, x₁₁)
  have harg : HasFDerivAt (fun w : ℝ × ℝ × ℝ × ℝ ↦ p - q + w.2.2.1 - w.2.1) _ x :=
    ((hasFDerivAt_const (p - q) x).add (hasFDerivAt_quad2 x)).sub (hasFDerivAt_quad1 x)
  refine ((((harg.log (ne_of_gt hpos)).const_mul (q ^ 2 - p ^ 2)).add
    ((hasFDerivAt_quad0 x).mul ((hasFDerivAt_quad2 x).sub (hasFDerivAt_quad1 x)))).add
    (((hasFDerivAt_quad0 x).sub (hasFDerivAt_quad3 x)).const_mul (p - q))).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨v₀, v₁, v₂, v₃⟩ ↦ ?_
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.coe_comp, zero_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Function.comp_apply,
    Pi.sub_apply, smul_eq_mul, quadFDerivLinear_apply, lpKdVD0, lpKdVD1, lpKdVD2, lpKdVD3, x]
  ring

/-- Vanishing of the 2D discrete Euler--Lagrange equation for `lpKdVQuadLagrangian` on any
4-quad patch solving the H1 quad equations on the positive domain. -/
theorem discreteEulerLagrange_lpKdV_eq_zero (p q : ℝ) (u : ℤ → ℤ → ℝ) (n m : ℤ)
    (h01 : 0 < p - q + u (n - 1) (m + 1) - u n m)
    (h10 : 0 < p - q + u n m - u (n + 1) (m - 1))
    (hq10 : (u n (m + 1) - u (n - 1) m) * (p - q + u (n - 1) (m + 1) - u n m) = q ^ 2 - p ^ 2)
    (hq01 : (u (n + 1) m - u n (m - 1)) * (p - q + u n m - u (n + 1) (m - 1)) = q ^ 2 - p ^ 2) :
    discreteEulerLagrange (lpKdVD0 p q) (lpKdVD1 p q) (lpKdVD2 p q) (lpKdVD3 p q) u n m = 0 := by
  simp only [discreteEulerLagrange_apply, quadEval2D_apply, lpKdVD0, lpKdVD1, lpKdVD2, lpKdVD3]
  rw [show n - 1 + 1 = n by omega, show m - 1 + 1 = m by omega]
  have r1 := (div_eq_iff (ne_of_gt h01)).mpr hq10.symm
  have r2 := (div_eq_iff (ne_of_gt h10)).mpr hq01.symm
  rw [neg_div, r1, r2]; ring

/-- Concrete non-constant linear H1 solution `u(n, m) = (1 / 2) n + (5 / 2) m` for `p = 1, q = 2`.
-/
@[expose] noncomputable def lpKdVLinearSolution (n m : ℤ) : ℝ :=
  (1 / 2 : ℝ) * n + (5 / 2 : ℝ) * m

theorem lpKdVLinearSolution_pos (i j : ℤ) :
    0 < (1 : ℝ) - 2 + lpKdVLinearSolution i (j + 1) - lpKdVLinearSolution (i + 1) j := by
  simp only [lpKdVLinearSolution]; push_cast; ring_nf; norm_num

theorem lpKdVLinearSolution_eq (i j : ℤ) :
    (lpKdVLinearSolution (i + 1) (j + 1) - lpKdVLinearSolution i j) *
        ((1 : ℝ) - 2 + lpKdVLinearSolution i (j + 1) - lpKdVLinearSolution (i + 1) j) =
      (2 : ℝ) ^ 2 - 1 ^ 2 := by
  simp only [lpKdVLinearSolution]; push_cast; ring

theorem lpKdVLinearSolution_critical (n m : ℤ) :
    HasDerivAt
      (fun ε ↦ quadPatchAction (lpKdVQuadLagrangian 1 2)
        (fun i j ↦ lpKdVLinearSolution i j + ε * siteBump2D n m i j) n m)
      0 0 := by
  have hn : n - 1 + 1 = n := by omega
  have hm : m - 1 + 1 = m := by omega
  have p10 := lpKdVLinearSolution_pos (n - 1) m; rw [hn] at p10
  have p01 := lpKdVLinearSolution_pos n (m - 1); rw [hm] at p01
  have e10 := lpKdVLinearSolution_eq (n - 1) m; rw [hn] at e10
  have e01 := lpKdVLinearSolution_eq n (m - 1); rw [hm] at e01
  have hEL := discreteEulerLagrange_lpKdV_eq_zero 1 2 lpKdVLinearSolution n m p10 p01 e10 e01
  have hd := hasDerivAt_quadPatchAction (lpKdVQuadLagrangian 1 2)
    (lpKdVD0 1 2) (lpKdVD1 1 2) (lpKdVD2 1 2) (lpKdVD3 1 2) lpKdVLinearSolution n m
    (hasFDerivAt_lpKdVQuadLagrangian 1 2 (lpKdVLinearSolution_pos n m))
    (hasFDerivAt_lpKdVQuadLagrangian 1 2 (lpKdVLinearSolution_pos (n - 1) m))
    (hasFDerivAt_lpKdVQuadLagrangian 1 2 (lpKdVLinearSolution_pos n (m - 1)))
    (hasFDerivAt_lpKdVQuadLagrangian 1 2 (lpKdVLinearSolution_pos (n - 1) (m - 1)))
  rwa [hEL] at hd

/-- Concrete non-constant rational 1-soliton H1 solution
`u(n, m) = -(5 / 2) n - (5 / 2) m + 2 / (1 + (1 / 2)^n * (1 / 3)^m)` for `p = 3, q = 2`. -/
@[expose] noncomputable def lpKdVRationalSolution (n m : ℤ) : ℝ :=
  -(5 / 2 : ℝ) * n - (5 / 2 : ℝ) * m + 2 / (1 + (1 / 2 : ℝ) ^ n * (1 / 3 : ℝ) ^ m)

private theorem lpKdVRationalSolution_pos_and_eq (i j : ℤ) :
    0 < (3 : ℝ) - 2 + lpKdVRationalSolution i (j + 1) - lpKdVRationalSolution (i + 1) j ∧
      (lpKdVRationalSolution (i + 1) (j + 1) - lpKdVRationalSolution i j) *
        ((3 : ℝ) - 2 + lpKdVRationalSolution i (j + 1) - lpKdVRationalSolution (i + 1) j) =
      (2 : ℝ) ^ 2 - 3 ^ 2 := by
  set s : ℝ := (1 / 2 : ℝ) ^ i * (1 / 3 : ℝ) ^ j
  have hs : 0 < s := mul_pos (zpow_pos (by norm_num) i) (zpow_pos (by norm_num) j)
  have h10 : (1 / 2 : ℝ) ^ (i + 1) * (1 / 3 : ℝ) ^ j = s / 2 := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have h01 : (1 / 2 : ℝ) ^ i * (1 / 3 : ℝ) ^ (j + 1) = s / 3 := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have h11 : (1 / 2 : ℝ) ^ (i + 1) * (1 / 3 : ℝ) ^ (j + 1) = s / 6 := by
    rw [zpow_add₀ (by norm_num), zpow_add₀ (by norm_num), zpow_one, zpow_one]; ring
  have d0 : 1 + s ≠ 0 := by linarith
  have d1 : 1 + s / 2 ≠ 0 := by linarith
  have d2 : 1 + s / 3 ≠ 0 := by linarith
  have d3 : 1 + s / 6 ≠ 0 := by linarith
  have harg : (3 : ℝ) - 2 + lpKdVRationalSolution i (j + 1) - lpKdVRationalSolution (i + 1) j =
      ((1 + s / 6) * (1 + s)) / ((1 + s / 3) * (1 + s / 2)) := by
    simp only [lpKdVRationalSolution, h10, h01]; push_cast
    field_simp [d0, d1, d2, d3]; ring
  have hdiag : lpKdVRationalSolution (i + 1) (j + 1) - lpKdVRationalSolution i j =
      -5 * ((1 + s / 3) * (1 + s / 2)) / ((1 + s / 6) * (1 + s)) := by
    simp only [lpKdVRationalSolution, h11]; push_cast
    field_simp [d0, d1, d2, d3]; ring
  refine ⟨?_, ?_⟩
  · rw [harg]
    exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
  · rw [hdiag, harg]; field_simp; ring

theorem lpKdVRationalSolution_critical (n m : ℤ) :
    HasDerivAt
      (fun ε ↦ quadPatchAction (lpKdVQuadLagrangian 3 2)
        (fun i j ↦ lpKdVRationalSolution i j + ε * siteBump2D n m i j) n m)
      0 0 := by
  have hn : n - 1 + 1 = n := by omega
  have hm : m - 1 + 1 = m := by omega
  have p10 := (lpKdVRationalSolution_pos_and_eq (n - 1) m).1; rw [hn] at p10
  have p01 := (lpKdVRationalSolution_pos_and_eq n (m - 1)).1; rw [hm] at p01
  have e10 := (lpKdVRationalSolution_pos_and_eq (n - 1) m).2; rw [hn] at e10
  have e01 := (lpKdVRationalSolution_pos_and_eq n (m - 1)).2; rw [hm] at e01
  have hEL := discreteEulerLagrange_lpKdV_eq_zero 3 2 lpKdVRationalSolution n m p10 p01 e10 e01
  have hd := hasDerivAt_quadPatchAction (lpKdVQuadLagrangian 3 2)
    (lpKdVD0 3 2) (lpKdVD1 3 2) (lpKdVD2 3 2) (lpKdVD3 3 2) lpKdVRationalSolution n m
    (hasFDerivAt_lpKdVQuadLagrangian 3 2 (lpKdVRationalSolution_pos_and_eq n m).1)
    (hasFDerivAt_lpKdVQuadLagrangian 3 2 (lpKdVRationalSolution_pos_and_eq (n - 1) m).1)
    (hasFDerivAt_lpKdVQuadLagrangian 3 2 (lpKdVRationalSolution_pos_and_eq n (m - 1)).1)
    (hasFDerivAt_lpKdVQuadLagrangian 3 2 (lpKdVRationalSolution_pos_and_eq (n - 1) (m - 1)).1)
  rwa [hEL] at hd

/-- Symmetric Lobb--Nijhoff H1 multiform quad Lagrangian
`x₀₀ * x₁₀ - x₀₀ * x₀₁ - (p - q) * Real.log |x₀₀ - x₁₁|`. -/
@[expose] noncomputable def h1MultiformLagrangian (p q : ℝ) (x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) : ℝ :=
  x₀₀ * x₁₀ - x₀₀ * x₀₁ - (p - q) * Real.log |x₀₀ - x₁₁|

theorem h1MultiformLagrangian_skew (p q x₀₀ x₁₀ x₀₁ x₁₁ : ℝ) :
    h1MultiformLagrangian q p x₀₀ x₀₁ x₁₀ x₁₁ =
      -h1MultiformLagrangian p q x₀₀ x₁₀ x₀₁ x₁₁ := by
  simp only [h1MultiformLagrangian]; ring

private theorem h1_log_ratio_identity {a b c x y α β : ℝ}
    (ha : α ≠ 0) (hb : β ≠ 0)
    (hsum : α * b * c + β * a * c - (α + β) * a * b = 0)
    (hx : x * (c - a) = β) (hy : y * (b - c) = α) :
    x * a = y * b := by
  have h1 : α * b * (c - a) = β * a * (b - c) := by linear_combination hsum
  have h2 : α * β * (x * a) = α * β * (y * b) := by
    calc α * β * (x * a)
        = (β * a * (b - c)) * x * y := by rw [← hy]; ring
      _ = (α * b * (c - a)) * x * y := by rw [← h1]
      _ = α * β * (y * b) := by rw [← hx]; ring
  exact mul_left_cancel₀ (mul_ne_zero ha hb) h2

/-- On any elementary 3-cube solving the six consistent H1 quad equations
`(x₀₀ - x₁₁)(x₁₀ - x₀₁) = α - β` with pairwise distinct parameters `p, q, r`, the 3D multiform
cube action of `h1MultiformLagrangian` vanishes identically. -/
theorem cubeBoxAction3D_h1MultiformLagrangian_eq_zero {p q r : ℝ}
    (hpq : p ≠ q) (hqr : q ≠ r) (hrp : r ≠ p)
    (u : ℤ → ℤ → ℤ → ℝ) (l m n : ℤ)
    (h01_0 : (u l m n - u l (m + 1) (n + 1)) * (u l (m + 1) n - u l m (n + 1)) = q - r)
    (h01_1 : (u (l + 1) m n - u (l + 1) (m + 1) (n + 1)) *
      (u (l + 1) (m + 1) n - u (l + 1) m (n + 1)) = q - r)
    (h12_0 : (u l m n - u (l + 1) m (n + 1)) * (u l m (n + 1) - u (l + 1) m n) = r - p)
    (h12_1 : (u l (m + 1) n - u (l + 1) (m + 1) (n + 1)) *
      (u l (m + 1) (n + 1) - u (l + 1) (m + 1) n) = r - p)
    (h20_0 : (u l m n - u (l + 1) (m + 1) n) * (u (l + 1) m n - u l (m + 1) n) = p - q)
    (h20_1 : (u l m (n + 1) - u (l + 1) (m + 1) (n + 1)) *
      (u (l + 1) m (n + 1) - u l (m + 1) (n + 1)) = p - q) :
    cubeBoxAction3D (h1MultiformLagrangian q r) (h1MultiformLagrangian r p)
      (h1MultiformLagrangian p q) u l m n = 0 := by
  set u₀₀₀ := u l m n; set u₁₀₀ := u (l + 1) m n
  set u₀₁₀ := u l (m + 1) n; set u₀₀₁ := u l m (n + 1)
  set u₁₁₀ := u (l + 1) (m + 1) n; set u₀₁₁ := u l (m + 1) (n + 1)
  set u₁₀₁ := u (l + 1) m (n + 1); set u₁₁₁ := u (l + 1) (m + 1) (n + 1)
  have dpq : p - q ≠ 0 := sub_ne_zero.mpr hpq
  have dqr : q - r ≠ 0 := sub_ne_zero.mpr hqr
  have drp : r - p ≠ 0 := sub_ne_zero.mpr hrp
  have a0 : u₀₀₀ - u₁₁₀ ≠ 0 := left_ne_zero_of_mul (h20_0 ▸ dpq)
  have b0 : u₀₀₀ - u₀₁₁ ≠ 0 := left_ne_zero_of_mul (h01_0 ▸ dqr)
  have c0 : u₀₀₀ - u₁₀₁ ≠ 0 := left_ne_zero_of_mul (h12_0 ▸ drp)
  have a1 : u₁₀₀ - u₁₁₁ ≠ 0 := left_ne_zero_of_mul (h01_1 ▸ dqr)
  have b1 : u₀₁₀ - u₁₁₁ ≠ 0 := left_ne_zero_of_mul (h12_1 ▸ drp)
  have c1 : u₀₀₁ - u₁₁₁ ≠ 0 := left_ne_zero_of_mul (h20_1 ▸ dpq)
  have r20 : (p - q) / (u₀₀₀ - u₁₁₀) = u₁₀₀ - u₀₁₀ :=
    (div_eq_iff a0).mpr (by linear_combination -h20_0)
  have r01 : (q - r) / (u₀₀₀ - u₀₁₁) = u₀₁₀ - u₀₀₁ :=
    (div_eq_iff b0).mpr (by linear_combination -h01_0)
  have r12 : (r - p) / (u₀₀₀ - u₁₀₁) = u₀₀₁ - u₁₀₀ :=
    (div_eq_iff c0).mpr (by linear_combination -h12_0)
  have hs : (p - q) / (u₀₀₀ - u₁₁₀) + (q - r) / (u₀₀₀ - u₀₁₁) + (r - p) / (u₀₀₀ - u₁₀₁) = 0 := by
    rw [r20, r01, r12]; ring
  have hsum : (p - q) * (u₀₀₀ - u₀₁₁) * (u₀₀₀ - u₁₀₁) +
      (q - r) * (u₀₀₀ - u₁₁₀) * (u₀₀₀ - u₁₀₁) -
      ((p - q) + (q - r)) * (u₀₀₀ - u₁₁₀) * (u₀₀₀ - u₀₁₁) = 0 := by
    calc (p - q) * (u₀₀₀ - u₀₁₁) * (u₀₀₀ - u₁₀₁) +
          (q - r) * (u₀₀₀ - u₁₁₀) * (u₀₀₀ - u₁₀₁) -
          ((p - q) + (q - r)) * (u₀₀₀ - u₁₁₀) * (u₀₀₀ - u₀₁₁)
        = ((p - q) / (u₀₀₀ - u₁₁₀) + (q - r) / (u₀₀₀ - u₀₁₁) + (r - p) / (u₀₀₀ - u₁₀₁)) *
            ((u₀₀₀ - u₁₁₀) * (u₀₀₀ - u₀₁₁) * (u₀₀₀ - u₁₀₁)) := by
          field_simp; ring
      _ = 0 := by rw [hs, zero_mul]
  have h01_1' : (u₁₀₀ - u₁₁₁) * ((u₀₀₀ - u₁₀₁) - (u₀₀₀ - u₁₁₀)) = q - r := by
    linear_combination h01_1
  have h20_1' : (u₀₀₁ - u₁₁₁) * ((u₀₀₀ - u₀₁₁) - (u₀₀₀ - u₁₀₁)) = p - q := by
    linear_combination h20_1
  have hdet1 : (u₁₀₀ - u₁₁₁) * (u₀₀₀ - u₁₁₀) = (u₀₀₁ - u₁₁₁) * (u₀₀₀ - u₀₁₁) :=
    h1_log_ratio_identity dpq dqr hsum h01_1' h20_1'
  have hsum2 : (q - r) * (u₀₀₀ - u₁₀₁) * (u₀₀₀ - u₁₁₀) +
      (r - p) * (u₀₀₀ - u₀₁₁) * (u₀₀₀ - u₁₁₀) -
      ((q - r) + (r - p)) * (u₀₀₀ - u₀₁₁) * (u₀₀₀ - u₁₀₁) = 0 := by linear_combination hsum
  have h12_1' : (u₀₁₀ - u₁₁₁) * ((u₀₀₀ - u₁₁₀) - (u₀₀₀ - u₀₁₁)) = r - p := by
    linear_combination h12_1
  have hdet2 : (u₀₁₀ - u₁₁₁) * (u₀₀₀ - u₀₁₁) = (u₁₀₀ - u₁₁₁) * (u₀₀₀ - u₁₀₁) :=
    h1_log_ratio_identity dqr drp hsum2 h12_1' h01_1'
  have hlog1 : Real.log |u₁₀₀ - u₁₁₁| - Real.log |u₀₀₀ - u₀₁₁| =
      Real.log |u₀₀₁ - u₁₁₁| - Real.log |u₀₀₀ - u₁₁₀| := by
    have habs : |u₁₀₀ - u₁₁₁| * |u₀₀₀ - u₁₁₀| = |u₀₀₁ - u₁₁₁| * |u₀₀₀ - u₀₁₁| := by
      rw [← abs_mul, ← abs_mul, hdet1]
    have hl := congrArg Real.log habs
    rw [Real.log_mul (abs_ne_zero.mpr a1) (abs_ne_zero.mpr a0),
      Real.log_mul (abs_ne_zero.mpr c1) (abs_ne_zero.mpr b0)] at hl
    linarith
  have hlog2 : Real.log |u₀₁₀ - u₁₁₁| - Real.log |u₀₀₀ - u₁₀₁| =
      Real.log |u₀₀₁ - u₁₁₁| - Real.log |u₀₀₀ - u₁₁₀| := by
    have habs : |u₀₁₀ - u₁₁₁| * |u₀₀₀ - u₀₁₁| = |u₁₀₀ - u₁₁₁| * |u₀₀₀ - u₁₀₁| := by
      rw [← abs_mul, ← abs_mul, hdet2]
    have hl := congrArg Real.log habs
    rw [Real.log_mul (abs_ne_zero.mpr b1) (abs_ne_zero.mpr b0),
      Real.log_mul (abs_ne_zero.mpr a1) (abs_ne_zero.mpr c0)] at hl
    linarith
  have hpoly : (u₁₀₀ * u₁₁₀ - u₁₀₀ * u₁₀₁ - (u₀₀₀ * u₀₁₀ - u₀₀₀ * u₀₀₁)) +
      (u₀₁₀ * u₀₁₁ - u₀₁₀ * u₁₁₀ - (u₀₀₀ * u₀₀₁ - u₀₀₀ * u₁₀₀)) +
      (u₀₀₁ * u₁₀₁ - u₀₀₁ * u₀₁₁ - (u₀₀₀ * u₁₀₀ - u₀₀₀ * u₀₁₀)) = 0 := by
    have e1 : u₁₁₀ * (u₁₀₀ - u₀₁₀) = u₀₀₀ * (u₁₀₀ - u₀₁₀) - (p - q) := by linear_combination -h20_0
    have e2 : u₀₁₁ * (u₀₁₀ - u₀₀₁) = u₀₀₀ * (u₀₁₀ - u₀₀₁) - (q - r) := by linear_combination -h01_0
    have e3 : u₁₀₁ * (u₀₀₁ - u₁₀₀) = u₀₀₀ * (u₀₀₁ - u₁₀₀) - (r - p) := by linear_combination -h12_0
    linear_combination e1 + e2 + e3
  simp only [cubeBoxAction3D_eq_cubeEval3D, cubeEval3D_apply, cubeActionFn_apply,
    h1MultiformLagrangian]
  change (u₁₀₀ * u₁₁₀ - u₁₀₀ * u₁₀₁ - (q - r) * Real.log |u₁₀₀ - u₁₁₁| -
      (u₀₀₀ * u₀₁₀ - u₀₀₀ * u₀₀₁ - (q - r) * Real.log |u₀₀₀ - u₀₁₁|)) +
    (u₀₁₀ * u₀₁₁ - u₀₁₀ * u₁₁₀ - (r - p) * Real.log |u₀₁₀ - u₁₁₁| -
      (u₀₀₀ * u₀₀₁ - u₀₀₀ * u₁₀₀ - (r - p) * Real.log |u₀₀₀ - u₁₀₁|)) +
    (u₀₀₁ * u₁₀₁ - u₀₀₁ * u₀₁₁ - (p - q) * Real.log |u₀₀₁ - u₁₁₁| -
      (u₀₀₀ * u₁₀₀ - u₀₀₀ * u₀₁₀ - (p - q) * Real.log |u₀₀₀ - u₁₁₀|)) = 0
  linear_combination hpoly - (q - r) * hlog1 - (r - p) * hlog2

end Witnesses

end PaperLib.Dynamics
