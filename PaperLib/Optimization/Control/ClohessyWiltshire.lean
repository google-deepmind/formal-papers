module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Clohessy–Wiltshire (Hill) Relative Orbital Dynamics and Electric-Thrust ZOH Discretization

This module formalizes the linearized Clohessy–Wiltshire (Hill) relative-motion dynamics for
spacecraft rendezvous around a circular reference orbit of orbital rate $\gamma \in \mathbb{R}$,
together with the continuous electric-thrust zero-order-hold (ZOH) discretization:

1. **Clohessy–Wiltshire $3 \times 3$ blocks and $6 \times 6$ state-transition matrix**:
   explicit blocks `Dynamics.cwPhiRR`, `Dynamics.cwPhiRV`, `Dynamics.cwPhiVR`, `Dynamics.cwPhiVV`,
   assembled into the $6 \times 6$ state-transition matrix `Dynamics.cwSTM`, the two-time
   propagator `Dynamics.cwPropagator`, and the linearized Hill ODE generator `Dynamics.cwGenerator`.
2. **Fundamental matrix identities**: initial condition `Dynamics.cwSTM_zero`, generator
   commutation `Dynamics.cwGenerator_mul_cwSTM`, entrywise and vector-valued differential equations
   `Dynamics.hasDerivAt_cwSTM` and `Dynamics.hasDerivAt_cwSTM_mulVec`, semigroup and cocycle laws
   `Dynamics.cwSTM_add` and `Dynamics.cwPropagator_cocycle`, unit determinant `Dynamics.det_cwSTM`,
   and explicit invertibility `Dynamics.cwSTM_neg_mul`, `Dynamics.cwSTM_mul_neg`, and
   `Dynamics.cwSTM_inv`.
3. **Continuous electric-thrust ZOH control matrix and sampled-data trajectory**: input matrix
   `Dynamics.cwThrustInputMat`, integral control matrix `Dynamics.cwControlMat`, exact closed-form
   trigonometric evaluation `Dynamics.cwControlMat_eq_closedForm`, variation-of-constants change of
   variables `Dynamics.cwVariationOfConstants_eq_cwControlMat`, exact sampled-data trajectory
   formula `Dynamics.cw_sampled_data_trajectory`, and continuous-time solution existence
   `Dynamics.hasDerivAt_cwSampledTrajectory`.
4. **Full column rank, injectivity, and sharpness witnesses**: injectivity and rank $3$ of
   `Dynamics.cwControlMat` on $0 < |\gamma \Delta t| < 2\pi$ for $m_s \neq 0$, together with
   nontrivial positive witnesses (including the half-orbit $\gamma \Delta t = \pi$) and endpoint
   sharpness counterexamples at $\gamma \Delta t = 0$ and $\gamma \Delta t = 2\pi$.

## Main declarations

- `Dynamics.cwPhiRR`, `Dynamics.cwPhiRV`, `Dynamics.cwPhiVR`, `Dynamics.cwPhiVV`,
  `Dynamics.cwSTM`, `Dynamics.cwPropagator`, `Dynamics.cwGenerator`, `Dynamics.trace_cwGenerator`.
- `Dynamics.cwSTM_zero`, `Dynamics.cwGenerator_mul_cwSTM`, `Dynamics.hasDerivAt_cwSTM`,
  `Dynamics.hasDerivAt_cwSTM_mulVec`, `Dynamics.hasDerivAt_cwSTM_sub_mulVec`,
  `Dynamics.cwSTM_add`, `Dynamics.cwPropagator_cocycle`, `Dynamics.cwSTM_neg_mul`,
  `Dynamics.cwSTM_mul_neg`, `Dynamics.det_cwSTM`, `Dynamics.isUnit_cwSTM`, `Dynamics.cwSTM_inv`.
- `Dynamics.cwThrustInputMat`, `Dynamics.cwControlMat`, `Dynamics.cwControlClosedForm`,
  `Dynamics.cwControlMat_eq_closedForm`, `Dynamics.cwVariationOfConstants_eq_cwControlMat`,
  `Dynamics.cwGenerator_mul_cwControlMat_add`, `Dynamics.cw_sampled_data_trajectory`,
  `Dynamics.hasDerivAt_cwSampledTrajectory`.
- `Dynamics.cwControlMat_mulVec_injective_of_abs`, `Dynamics.cwControlMat_mulVec_injective`,
  `Dynamics.ker_cwControlMat_mulVecLin`, `Dynamics.rank_cwControlMat`,
  `Dynamics.witness_cwControlMat_injective_half_orbit`,
  `Dynamics.witness_not_injective_cwControlMat_two_pi`,
  `Dynamics.witness_not_injective_cwControlMat_zero`,
  `Dynamics.witness_cw_sampled_data_trajectory`.

## References

* Luke Fina, Christopher Petersen, *A Hybrid Perspective on Suboptimal Mixed-Integer Quadratic
  Programming*, arXiv:2507.02772 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Matrix

/-! ### Clohessy–Wiltshire $3 \times 3$ blocks, $6 \times 6$ STM, and Hill generator -/

section Blocks

/-- Position-to-position $3 \times 3$ Clohessy–Wiltshire transition block $\Phi_{rr}(\gamma, t)$
for orbital rate $\gamma$ and elapsed time $t$. -/
noncomputable def cwPhiRR (γ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then 4 - 3 * Real.cos (γ * t)
    else if i.val = 1 ∧ j.val = 0 then 6 * (Real.sin (γ * t) - γ * t)
    else if i.val = 1 ∧ j.val = 1 then 1
    else if i.val = 2 ∧ j.val = 2 then Real.cos (γ * t)
    else 0

/-- Definitional characterization of `Dynamics.cwPhiRR`. -/
theorem cwPhiRR_def (γ t : ℝ) :
    cwPhiRR γ t = Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val = 0 then 4 - 3 * Real.cos (γ * t)
      else if i.val = 1 ∧ j.val = 0 then 6 * (Real.sin (γ * t) - γ * t)
      else if i.val = 1 ∧ j.val = 1 then 1
      else if i.val = 2 ∧ j.val = 2 then Real.cos (γ * t)
      else 0 := rfl

/-- Entrywise evaluation of `Dynamics.cwPhiRR`. -/
@[simp, grind =]
lemma cwPhiRR_apply (γ t : ℝ) (i j : Fin 3) :
    cwPhiRR γ t i j =
      if i.val = 0 ∧ j.val = 0 then 4 - 3 * Real.cos (γ * t)
      else if i.val = 1 ∧ j.val = 0 then 6 * (Real.sin (γ * t) - γ * t)
      else if i.val = 1 ∧ j.val = 1 then 1
      else if i.val = 2 ∧ j.val = 2 then Real.cos (γ * t)
      else 0 := rfl

/-- Velocity-to-position $3 \times 3$ Clohessy–Wiltshire transition block $\Phi_{rv}(\gamma, t)$
for nonzero orbital rate $\gamma$ and elapsed time $t$. -/
noncomputable def cwPhiRV (γ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then Real.sin (γ * t) / γ
    else if i.val = 0 ∧ j.val = 1 then 2 * (1 - Real.cos (γ * t)) / γ
    else if i.val = 1 ∧ j.val = 0 then 2 * (Real.cos (γ * t) - 1) / γ
    else if i.val = 1 ∧ j.val = 1 then (4 * Real.sin (γ * t) - 3 * (γ * t)) / γ
    else if i.val = 2 ∧ j.val = 2 then Real.sin (γ * t) / γ
    else 0

/-- Definitional characterization of `Dynamics.cwPhiRV`. -/
theorem cwPhiRV_def (γ t : ℝ) :
    cwPhiRV γ t = Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val = 0 then Real.sin (γ * t) / γ
      else if i.val = 0 ∧ j.val = 1 then 2 * (1 - Real.cos (γ * t)) / γ
      else if i.val = 1 ∧ j.val = 0 then 2 * (Real.cos (γ * t) - 1) / γ
      else if i.val = 1 ∧ j.val = 1 then (4 * Real.sin (γ * t) - 3 * (γ * t)) / γ
      else if i.val = 2 ∧ j.val = 2 then Real.sin (γ * t) / γ
      else 0 := rfl

/-- Entrywise evaluation of `Dynamics.cwPhiRV`. -/
@[simp, grind =]
lemma cwPhiRV_apply (γ t : ℝ) (i j : Fin 3) :
    cwPhiRV γ t i j =
      if i.val = 0 ∧ j.val = 0 then Real.sin (γ * t) / γ
      else if i.val = 0 ∧ j.val = 1 then 2 * (1 - Real.cos (γ * t)) / γ
      else if i.val = 1 ∧ j.val = 0 then 2 * (Real.cos (γ * t) - 1) / γ
      else if i.val = 1 ∧ j.val = 1 then (4 * Real.sin (γ * t) - 3 * (γ * t)) / γ
      else if i.val = 2 ∧ j.val = 2 then Real.sin (γ * t) / γ
      else 0 := rfl

/-- Position-to-velocity $3 \times 3$ Clohessy–Wiltshire transition block $\Phi_{vr}(\gamma, t)$
for orbital rate $\gamma$ and elapsed time $t$. -/
noncomputable def cwPhiVR (γ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then 3 * γ * Real.sin (γ * t)
    else if i.val = 1 ∧ j.val = 0 then 6 * γ * (Real.cos (γ * t) - 1)
    else if i.val = 2 ∧ j.val = 2 then -(γ * Real.sin (γ * t))
    else 0

/-- Definitional characterization of `Dynamics.cwPhiVR`. -/
theorem cwPhiVR_def (γ t : ℝ) :
    cwPhiVR γ t = Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val = 0 then 3 * γ * Real.sin (γ * t)
      else if i.val = 1 ∧ j.val = 0 then 6 * γ * (Real.cos (γ * t) - 1)
      else if i.val = 2 ∧ j.val = 2 then -(γ * Real.sin (γ * t))
      else 0 := rfl

/-- Entrywise evaluation of `Dynamics.cwPhiVR`. -/
@[simp, grind =]
lemma cwPhiVR_apply (γ t : ℝ) (i j : Fin 3) :
    cwPhiVR γ t i j =
      if i.val = 0 ∧ j.val = 0 then 3 * γ * Real.sin (γ * t)
      else if i.val = 1 ∧ j.val = 0 then 6 * γ * (Real.cos (γ * t) - 1)
      else if i.val = 2 ∧ j.val = 2 then -(γ * Real.sin (γ * t))
      else 0 := rfl

/-- Velocity-to-velocity $3 \times 3$ Clohessy–Wiltshire transition block $\Phi_{vv}(\gamma, t)$
for orbital rate $\gamma$ and elapsed time $t$. -/
noncomputable def cwPhiVV (γ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then Real.cos (γ * t)
    else if i.val = 0 ∧ j.val = 1 then 2 * Real.sin (γ * t)
    else if i.val = 1 ∧ j.val = 0 then -(2 * Real.sin (γ * t))
    else if i.val = 1 ∧ j.val = 1 then 4 * Real.cos (γ * t) - 3
    else if i.val = 2 ∧ j.val = 2 then Real.cos (γ * t)
    else 0

/-- Definitional characterization of `Dynamics.cwPhiVV`. -/
theorem cwPhiVV_def (γ t : ℝ) :
    cwPhiVV γ t = Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val = 0 then Real.cos (γ * t)
      else if i.val = 0 ∧ j.val = 1 then 2 * Real.sin (γ * t)
      else if i.val = 1 ∧ j.val = 0 then -(2 * Real.sin (γ * t))
      else if i.val = 1 ∧ j.val = 1 then 4 * Real.cos (γ * t) - 3
      else if i.val = 2 ∧ j.val = 2 then Real.cos (γ * t)
      else 0 := rfl

/-- Entrywise evaluation of `Dynamics.cwPhiVV`. -/
@[simp, grind =]
lemma cwPhiVV_apply (γ t : ℝ) (i j : Fin 3) :
    cwPhiVV γ t i j =
      if i.val = 0 ∧ j.val = 0 then Real.cos (γ * t)
      else if i.val = 0 ∧ j.val = 1 then 2 * Real.sin (γ * t)
      else if i.val = 1 ∧ j.val = 0 then -(2 * Real.sin (γ * t))
      else if i.val = 1 ∧ j.val = 1 then 4 * Real.cos (γ * t) - 3
      else if i.val = 2 ∧ j.val = 2 then Real.cos (γ * t)
      else 0 := rfl

/-- At elapsed time $0$, `Dynamics.cwPhiRR` is the $3 \times 3$ identity matrix. -/
@[simp]
lemma cwPhiRR_zero (γ : ℝ) : cwPhiRR γ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-- At elapsed time $0$, `Dynamics.cwPhiRV` is the zero matrix. -/
@[simp]
lemma cwPhiRV_zero (γ : ℝ) : cwPhiRV γ 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- At elapsed time $0$, `Dynamics.cwPhiVR` is the zero matrix. -/
@[simp]
lemma cwPhiVR_zero (γ : ℝ) : cwPhiVR γ 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- At elapsed time $0$, `Dynamics.cwPhiVV` is the $3 \times 3$ identity matrix. -/
@[simp]
lemma cwPhiVV_zero (γ : ℝ) : cwPhiVV γ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp; norm_num

/-- The $6 \times 6$ Clohessy–Wiltshire (Hill) state-transition matrix
$\Phi_{\mathrm{CW}}(\gamma, t)$ assembled from `cwPhiRR`, `cwPhiRV`, `cwPhiVR`, `cwPhiVV`. -/
noncomputable def cwSTM (γ t : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if hi : i.val < 3 then
      if hj : j.val < 3 then
        cwPhiRR γ t ⟨i.val, hi⟩ ⟨j.val, hj⟩
      else
        cwPhiRV γ t ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩
    else
      if hj : j.val < 3 then
        cwPhiVR γ t ⟨i.val - 3, by omega⟩ ⟨j.val, hj⟩
      else
        cwPhiVV γ t ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩

/-- Definitional characterization of `Dynamics.cwSTM`. -/
theorem cwSTM_def (γ t : ℝ) :
    cwSTM γ t = Matrix.of fun i j ↦
      if hi : i.val < 3 then
        if hj : j.val < 3 then
          cwPhiRR γ t ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else
          cwPhiRV γ t ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩
      else
        if hj : j.val < 3 then
          cwPhiVR γ t ⟨i.val - 3, by omega⟩ ⟨j.val, hj⟩
        else
          cwPhiVV γ t ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩ := rfl

/-- Entrywise evaluation of `Dynamics.cwSTM`. -/
@[simp, grind =]
lemma cwSTM_apply (γ t : ℝ) (i j : Fin 6) :
    cwSTM γ t i j =
      if hi : i.val < 3 then
        if hj : j.val < 3 then
          cwPhiRR γ t ⟨i.val, hi⟩ ⟨j.val, hj⟩
        else
          cwPhiRV γ t ⟨i.val, hi⟩ ⟨j.val - 3, by omega⟩
      else
        if hj : j.val < 3 then
          cwPhiVR γ t ⟨i.val - 3, by omega⟩ ⟨j.val, hj⟩
        else
          cwPhiVV γ t ⟨i.val - 3, by omega⟩ ⟨j.val - 3, by omega⟩ := rfl

/-- Top-left $3 \times 3$ block of `Dynamics.cwSTM` equals `Dynamics.cwPhiRR`. -/
lemma cwSTM_castAdd_castAdd (γ t : ℝ) (i j : Fin 3) :
    cwSTM γ t (Fin.castAdd 3 i) (Fin.castAdd 3 j) = cwPhiRR γ t i j := by
  simp [cwSTM_apply]

/-- Top-right $3 \times 3$ block of `Dynamics.cwSTM` equals `Dynamics.cwPhiRV`. -/
lemma cwSTM_castAdd_natAdd (γ t : ℝ) (i j : Fin 3) :
    cwSTM γ t (Fin.castAdd 3 i) (Fin.natAdd 3 j) = cwPhiRV γ t i j := by
  simp [cwSTM_apply]

/-- Bottom-left $3 \times 3$ block of `Dynamics.cwSTM` equals `Dynamics.cwPhiVR`. -/
lemma cwSTM_natAdd_castAdd (γ t : ℝ) (i j : Fin 3) :
    cwSTM γ t (Fin.natAdd 3 i) (Fin.castAdd 3 j) = cwPhiVR γ t i j := by
  simp [cwSTM_apply]

/-- Bottom-right $3 \times 3$ block of `Dynamics.cwSTM` equals `Dynamics.cwPhiVV`. -/
lemma cwSTM_natAdd_natAdd (γ t : ℝ) (i j : Fin 3) :
    cwSTM γ t (Fin.natAdd 3 i) (Fin.natAdd 3 j) = cwPhiVV γ t i j := by
  simp [cwSTM_apply]

/-- Two-time Clohessy–Wiltshire propagator $\Phi_{\mathrm{CW}}(\gamma; t, t_0) =
\Phi_{\mathrm{CW}}(\gamma, t - t_0)$. -/
noncomputable def cwPropagator (γ t t₀ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  cwSTM γ (t - t₀)

/-- Definitional characterization of `Dynamics.cwPropagator`. -/
theorem cwPropagator_def (γ t t₀ : ℝ) :
    cwPropagator γ t t₀ = cwSTM γ (t - t₀) := rfl

/-- Entrywise evaluation of `Dynamics.cwPropagator`. -/
@[simp, grind =]
lemma cwPropagator_apply (γ t t₀ : ℝ) (i j : Fin 6) :
    cwPropagator γ t t₀ i j = cwSTM γ (t - t₀) i j := rfl

/-- Linearized Clohessy–Wiltshire (Hill) ODE generator matrix $A_{\mathrm{CW}}(\gamma)$ for
state $(x, y, z, \dot{x}, \dot{y}, \dot{z})^T$:
$\ddot{x} = 3\gamma^2 x + 2\gamma \dot{y}$, $\ddot{y} = -2\gamma \dot{x}$,
$\ddot{z} = -\gamma^2 z$. -/
def cwGenerator (γ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 3 then 1
    else if i.val = 1 ∧ j.val = 4 then 1
    else if i.val = 2 ∧ j.val = 5 then 1
    else if i.val = 3 ∧ j.val = 0 then 3 * γ ^ 2
    else if i.val = 3 ∧ j.val = 4 then 2 * γ
    else if i.val = 4 ∧ j.val = 3 then -(2 * γ)
    else if i.val = 5 ∧ j.val = 2 then -(γ ^ 2)
    else 0

/-- Definitional characterization of `Dynamics.cwGenerator`. -/
theorem cwGenerator_def (γ : ℝ) :
    cwGenerator γ = Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val = 3 then 1
      else if i.val = 1 ∧ j.val = 4 then 1
      else if i.val = 2 ∧ j.val = 5 then 1
      else if i.val = 3 ∧ j.val = 0 then 3 * γ ^ 2
      else if i.val = 3 ∧ j.val = 4 then 2 * γ
      else if i.val = 4 ∧ j.val = 3 then -(2 * γ)
      else if i.val = 5 ∧ j.val = 2 then -(γ ^ 2)
      else 0 := rfl

/-- Entrywise evaluation of `Dynamics.cwGenerator`. -/
@[simp, grind =]
lemma cwGenerator_apply (γ : ℝ) (i j : Fin 6) :
    cwGenerator γ i j =
      if i.val = 0 ∧ j.val = 3 then 1
      else if i.val = 1 ∧ j.val = 4 then 1
      else if i.val = 2 ∧ j.val = 5 then 1
      else if i.val = 3 ∧ j.val = 0 then 3 * γ ^ 2
      else if i.val = 3 ∧ j.val = 4 then 2 * γ
      else if i.val = 4 ∧ j.val = 3 then -(2 * γ)
      else if i.val = 5 ∧ j.val = 2 then -(γ ^ 2)
      else 0 := rfl

/-- The Hill generator `Dynamics.cwGenerator` is traceless (reflecting volume preservation of
the linearized Hamiltonian flow). -/
@[simp]
theorem trace_cwGenerator (γ : ℝ) : (cwGenerator γ).trace = 0 := by
  simp [Matrix.trace, Fin.sum_univ_six]

end Blocks

/-! ### Fundamental matrix differential equation, semigroup, cocycle, and determinant -/

section FundamentalIdentities

private lemma hasDerivAt_cos_mul (γ t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (γ * s)) (-(γ * Real.sin (γ * t))) t := by
  have h1 : HasDerivAt (fun s ↦ γ * s) γ t := by
    simpa using (hasDerivAt_id t).const_mul γ
  exact ((Real.hasDerivAt_cos (γ * t)).comp t h1).congr_deriv (by ring)

private lemma hasDerivAt_sin_mul (γ t : ℝ) :
    HasDerivAt (fun s ↦ Real.sin (γ * s)) (γ * Real.cos (γ * t)) t := by
  have h1 : HasDerivAt (fun s ↦ γ * s) γ t := by
    simpa using (hasDerivAt_id t).const_mul γ
  exact ((Real.hasDerivAt_sin (γ * t)).comp t h1).congr_deriv (by ring)

/-- At elapsed time $0$, `Dynamics.cwSTM` equals the $6 \times 6$ identity matrix. -/
@[simp]
theorem cwSTM_zero (γ : ℝ) : cwSTM γ 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- At identical start and end times, `Dynamics.cwPropagator` equals the identity matrix. -/
@[simp]
lemma cwPropagator_self (γ t : ℝ) : cwPropagator γ t t = 1 := by
  rw [cwPropagator_def, sub_self, cwSTM_zero]

private lemma cwGenerator_mul_apply (γ : ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) :
    (cwGenerator γ * M) i j =
      if i.val = 0 then M 3 j
      else if i.val = 1 then M 4 j
      else if i.val = 2 then M 5 j
      else if i.val = 3 then 3 * γ ^ 2 * M 0 j + 2 * γ * M 4 j
      else if i.val = 4 then -(2 * γ) * M 3 j
      else -(γ ^ 2) * M 2 j := by
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_six, cwGenerator_apply]

private lemma mul_cwGenerator_apply (γ : ℝ) (M : Matrix (Fin 6) (Fin 6) ℝ) (i j : Fin 6) :
    (M * cwGenerator γ) i j =
      if j.val = 0 then 3 * γ ^ 2 * M i 3
      else if j.val = 1 then 0
      else if j.val = 2 then -(γ ^ 2) * M i 5
      else if j.val = 3 then M i 0 - 2 * γ * M i 4
      else if j.val = 4 then M i 1 + 2 * γ * M i 3
      else M i 2 := by
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, cwGenerator_apply] <;> ring

/-- For nonzero orbital rate $\gamma$, the Hill generator `Dynamics.cwGenerator` commutes with
the state-transition matrix `Dynamics.cwSTM`. -/
theorem cwGenerator_mul_cwSTM {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    cwGenerator γ * cwSTM γ t = cwSTM γ t * cwGenerator γ := by
  ext i j
  rw [cwGenerator_mul_apply, mul_cwGenerator_apply]
  fin_cases i <;> fin_cases j <;>
    simp [cwSTM_apply, cwPhiRR_apply, cwPhiRV_apply, cwPhiVR_apply, cwPhiVV_apply] <;>
    field_simp [hγ] <;>
    ring

private lemma continuous_cwPhiRR_entry (γ : ℝ) (i j : Fin 3) :
    Continuous (fun s ↦ cwPhiRR γ s i j) := by
  simp only [cwPhiRR_apply]
  split_ifs <;> first | exact continuous_const | fun_prop

private lemma continuous_cwPhiRV_entry (γ : ℝ) (i j : Fin 3) :
    Continuous (fun s ↦ cwPhiRV γ s i j) := by
  simp only [cwPhiRV_apply]
  split_ifs <;> first | exact continuous_const | fun_prop

private lemma continuous_cwPhiVR_entry (γ : ℝ) (i j : Fin 3) :
    Continuous (fun s ↦ cwPhiVR γ s i j) := by
  simp only [cwPhiVR_apply]
  split_ifs <;> first | exact continuous_const | fun_prop

private lemma continuous_cwPhiVV_entry (γ : ℝ) (i j : Fin 3) :
    Continuous (fun s ↦ cwPhiVV γ s i j) := by
  simp only [cwPhiVV_apply]
  split_ifs <;> first | exact continuous_const | fun_prop

/-- Entrywise continuity of `Dynamics.cwSTM` in the elapsed time parameter. -/
theorem continuous_cwSTM_entry (γ : ℝ) (i j : Fin 6) :
    Continuous (fun s ↦ cwSTM γ s i j) := by
  simp only [cwSTM_apply]
  split_ifs
  · exact continuous_cwPhiRR_entry γ _ _
  · exact continuous_cwPhiRV_entry γ _ _
  · exact continuous_cwPhiVR_entry γ _ _
  · exact continuous_cwPhiVV_entry γ _ _

/-- Entrywise fundamental matrix ODE: for $\gamma \neq 0$,
$\frac{d}{dt} \Phi_{\mathrm{CW}}(\gamma, t) =
A_{\mathrm{CW}}(\gamma) \Phi_{\mathrm{CW}}(\gamma, t)$. -/
theorem hasDerivAt_cwSTM {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) (i j : Fin 6) :
    HasDerivAt (fun s ↦ cwSTM γ s i j) ((cwGenerator γ * cwSTM γ t) i j) t := by
  rw [cwGenerator_mul_apply]
  have hc := hasDerivAt_cos_mul γ t
  have hs := hasDerivAt_sin_mul γ t
  have hlin : HasDerivAt (fun s ↦ γ * s) γ t := by
    simpa using (hasDerivAt_id t).const_mul γ
  fin_cases i <;> fin_cases j <;>
    simp only [cwSTM_apply, cwPhiRR_apply, cwPhiRV_apply, cwPhiVR_apply, cwPhiVV_apply] <;>
    dsimp <;>
    try exact (hasDerivAt_const t (0 : ℝ)).congr_deriv (by ring)
  · exact ((hasDerivAt_const t (4 : ℝ)).sub (hc.const_mul 3)).congr_deriv (by ring)
  · exact (hs.div_const γ).congr_deriv (by field_simp [hγ])
  · exact ((((hasDerivAt_const t (1 : ℝ)).sub hc).const_mul 2).div_const γ).congr_deriv
      (by field_simp [hγ]; ring)
  · exact ((hs.sub hlin).const_mul 6).congr_deriv (by ring)
  · exact hasDerivAt_const t (1 : ℝ)
  · exact (((hc.sub (hasDerivAt_const t 1)).const_mul 2).div_const γ).congr_deriv
      (by field_simp [hγ]; ring)
  · exact (((hs.const_mul 4).sub (hlin.const_mul 3)).div_const γ).congr_deriv
      (by field_simp [hγ])
  · exact hc
  · exact (hs.div_const γ).congr_deriv (by field_simp [hγ])
  · exact (hs.const_mul (3 * γ)).congr_deriv (by ring)
  · exact hc.congr_deriv (by field_simp [hγ]; ring)
  · exact (hs.const_mul 2).congr_deriv (by field_simp [hγ]; ring)
  · exact ((hc.sub (hasDerivAt_const t 1)).const_mul (6 * γ)).congr_deriv (by ring)
  · exact (hs.const_mul 2).neg.congr_deriv (by ring)
  · exact ((hc.const_mul 4).sub (hasDerivAt_const t 3)).congr_deriv (by ring)
  · exact (hs.const_mul γ).neg.congr_deriv (by ring)
  · exact hc.congr_deriv (by field_simp [hγ])

/-- Vector-valued fundamental ODE: for $\gamma \neq 0$ and any initial state $v \in \mathbb{R}^6$,
$s \mapsto \Phi_{\mathrm{CW}}(\gamma, s) v$ solves $\dot{x} = A_{\mathrm{CW}}(\gamma) x$. -/
theorem hasDerivAt_cwSTM_mulVec {γ : ℝ} (hγ : γ ≠ 0) (v : Fin 6 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ cwSTM γ s *ᵥ v) ((cwGenerator γ * cwSTM γ t) *ᵥ v) t := by
  rw [hasDerivAt_pi]
  intro i
  have hsum : HasDerivAt (fun s ↦ ∑ k : Fin 6, cwSTM γ s i k * v k)
      (∑ k : Fin 6, (cwGenerator γ * cwSTM γ t) i k * v k) t :=
    HasDerivAt.fun_sum fun k _ ↦ (hasDerivAt_cwSTM hγ t i k).mul_const (v k)
  simpa [Matrix.mulVec, dotProduct] using hsum

/-- Adjoint / integrating-factor derivative identity: for $\gamma \neq 0$ and any differentiable
curve $x : \mathbb{R} \to \mathbb{R}^6$,
$\frac{d}{d\tau}\bigl(\Phi_{\mathrm{CW}}(\gamma, T - \tau)\, x(\tau)\bigr) =
\Phi_{\mathrm{CW}}(\gamma, T - s)\,\bigl(x'(s) - A_{\mathrm{CW}}(\gamma)\, x(s)\bigr)$. -/
theorem hasDerivAt_cwSTM_sub_mulVec {γ : ℝ} (hγ : γ ≠ 0) {x : ℝ → Fin 6 → ℝ}
    {x' : Fin 6 → ℝ} {T s : ℝ} (hx : HasDerivAt x x' s) :
    HasDerivAt (fun τ ↦ cwSTM γ (T - τ) *ᵥ x τ)
      (cwSTM γ (T - s) *ᵥ (x' - cwGenerator γ *ᵥ x s)) s := by
  rw [hasDerivAt_pi]
  intro i
  have hx_i : ∀ k : Fin 6, HasDerivAt (fun τ ↦ x τ k) (x' k) s :=
    fun k ↦ hasDerivAt_pi.mp hx k
  have hsub : HasDerivAt (fun τ ↦ T - τ) (-1 : ℝ) s :=
    ((hasDerivAt_const s T).sub (hasDerivAt_id s)).congr_deriv (by ring)
  have hterm : ∀ k : Fin 6,
      HasDerivAt (fun τ ↦ cwSTM γ (T - τ) i k * x τ k)
        (-((cwSTM γ (T - s) * cwGenerator γ) i k) * x s k + cwSTM γ (T - s) i k * x' k) s := by
    intro k
    have hΦ : HasDerivAt (fun τ ↦ cwSTM γ (T - τ) i k)
        (-((cwSTM γ (T - s) * cwGenerator γ) i k)) s := by
      have hcomp := HasDerivAt.comp s (hasDerivAt_cwSTM hγ (T - s) i k) hsub
      rw [cwGenerator_mul_cwSTM hγ (T - s)] at hcomp
      simpa [Function.comp_def] using hcomp
    exact hΦ.mul (hx_i k)
  have hsum : HasDerivAt (fun τ ↦ ∑ k : Fin 6, cwSTM γ (T - τ) i k * x τ k)
      (∑ k : Fin 6, (-((cwSTM γ (T - s) * cwGenerator γ) i k) * x s k +
        cwSTM γ (T - s) i k * x' k)) s :=
    HasDerivAt.fun_sum fun k _ ↦ hterm k
  refine hsum.congr_deriv ?_
  have hrhs : (cwSTM γ (T - s) *ᵥ (x' - cwGenerator γ *ᵥ x s)) i =
      (cwSTM γ (T - s) *ᵥ x') i - ((cwSTM γ (T - s) * cwGenerator γ) *ᵥ x s) i := by
    rw [Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec]
  rw [hrhs]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    neg_mul, sub_eq_add_neg]
  ring

/-- Semigroup property of the Clohessy–Wiltshire state-transition matrix: for $\gamma \neq 0$,
$\Phi_{\mathrm{CW}}(\gamma, t_1 + t_2) =
\Phi_{\mathrm{CW}}(\gamma, t_1) \Phi_{\mathrm{CW}}(\gamma, t_2)$. -/
theorem cwSTM_add {γ : ℝ} (hγ : γ ≠ 0) (t₁ t₂ : ℝ) :
    cwSTM γ (t₁ + t₂) = cwSTM γ t₁ * cwSTM γ t₂ := by
  have hvec : ∀ v : Fin 6 → ℝ, cwSTM γ (t₁ + t₂) *ᵥ v = (cwSTM γ t₁ * cwSTM γ t₂) *ᵥ v := by
    intro v
    let g : ℝ → Fin 6 → ℝ := fun τ ↦ cwSTM γ (t₁ + t₂ - τ) *ᵥ (cwSTM γ τ *ᵥ v)
    have hderiv : ∀ τ : ℝ, deriv g τ = 0 := by
      intro τ
      have h1 := hasDerivAt_cwSTM_sub_mulVec hγ (T := t₁ + t₂) (hasDerivAt_cwSTM_mulVec hγ v τ)
      rw [Matrix.mulVec_mulVec, sub_self, Matrix.mulVec_zero] at h1
      exact h1.deriv
    have hconst : g t₂ = g 0 := is_const_of_deriv_eq_zero
      (fun τ ↦ (hasDerivAt_cwSTM_sub_mulVec hγ (T := t₁ + t₂)
        (hasDerivAt_cwSTM_mulVec hγ v τ)).differentiableAt)
      hderiv t₂ 0
    simpa [g, cwSTM_zero, Matrix.mulVec_mulVec] using hconst.symm
  ext i j
  have h := congr_fun (hvec (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single, op_smul_eq_smul, one_smul, Matrix.col_apply] using h

/-- Cocycle property of the two-time Clohessy–Wiltshire propagator: for $\gamma \neq 0$,
$\Phi_{\mathrm{CW}}(\gamma; t_2, t_1) \Phi_{\mathrm{CW}}(\gamma; t_1, t_0) =
\Phi_{\mathrm{CW}}(\gamma; t_2, t_0)$. -/
theorem cwPropagator_cocycle {γ : ℝ} (hγ : γ ≠ 0) (t₂ t₁ t₀ : ℝ) :
    cwPropagator γ t₂ t₁ * cwPropagator γ t₁ t₀ = cwPropagator γ t₂ t₀ := by
  rw [cwPropagator_def, cwPropagator_def, cwPropagator_def, ← cwSTM_add hγ,
    sub_add_sub_cancel]

/-- Left inverse of `Dynamics.cwSTM`: for $\gamma \neq 0$,
$\Phi_{\mathrm{CW}}(\gamma, -t) \Phi_{\mathrm{CW}}(\gamma, t) = I_6$. -/
theorem cwSTM_neg_mul {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    cwSTM γ (-t) * cwSTM γ t = 1 := by
  rw [← cwSTM_add hγ, neg_add_cancel, cwSTM_zero]

/-- Right inverse of `Dynamics.cwSTM`: for $\gamma \neq 0$,
$\Phi_{\mathrm{CW}}(\gamma, t) \Phi_{\mathrm{CW}}(\gamma, -t) = I_6$. -/
theorem cwSTM_mul_neg {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    cwSTM γ t * cwSTM γ (-t) = 1 := by
  rw [← cwSTM_add hγ, add_neg_cancel, cwSTM_zero]

/-- For $\gamma \neq 0$, the Clohessy–Wiltshire state-transition matrix is invertible as a unit
in $M_6(\mathbb{R})$. -/
theorem isUnit_cwSTM {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) : IsUnit (cwSTM γ t) :=
  ⟨⟨cwSTM γ t, cwSTM γ (-t), cwSTM_mul_neg hγ t, cwSTM_neg_mul hγ t⟩, rfl⟩

/-- Explicit matrix inverse of `Dynamics.cwSTM`: for $\gamma \neq 0$,
$\Phi_{\mathrm{CW}}(\gamma, t)^{-1} = \Phi_{\mathrm{CW}}(\gamma, -t)$. -/
theorem cwSTM_inv {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    (cwSTM γ t)⁻¹ = cwSTM γ (-t) :=
  Matrix.inv_eq_left_inv (cwSTM_neg_mul hγ t)

private def cwDetToFun (x : Fin 3 ⊕ Fin 3) : Fin 6 :=
  Sum.elim (fun i ↦ if i.val = 0 then 0 else if i.val = 1 then 3 else 4)
    (fun j ↦ if j.val = 0 then 1 else if j.val = 1 then 2 else 5) x

private def cwDetInvFun (k : Fin 6) : Fin 3 ⊕ Fin 3 :=
  if k.val = 0 then Sum.inl 0
  else if k.val = 1 then Sum.inr 0
  else if k.val = 2 then Sum.inr 1
  else if k.val = 3 then Sum.inl 1
  else if k.val = 4 then Sum.inl 2
  else Sum.inr 2

/-- Reindexing equivalence `Fin 3 ⊕ Fin 3 ≃ Fin 6` separating the coupled $(x, \dot{x}, \dot{y})$
subsystem (`0, 3, 4`) from the triangular $(y, z, \dot{z})$ subsystem (`1, 2, 5`). -/
private def cwDetEquiv : Fin 3 ⊕ Fin 3 ≃ Fin 6 where
  toFun := cwDetToFun
  invFun := cwDetInvFun
  left_inv x := by
    rcases x with i | j
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
  right_inv k := by fin_cases k <;> rfl

/-- Unit determinant of the Clohessy–Wiltshire state-transition matrix: for $\gamma \neq 0$,
$\det \Phi_{\mathrm{CW}}(\gamma, t) = 1$. -/
theorem det_cwSTM {γ : ℝ} (hγ : γ ≠ 0) (t : ℝ) :
    (cwSTM γ t).det = 1 := by
  let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := (cwSTM γ t).submatrix cwDetEquiv cwDetEquiv
  have hdet_eq : M.det = (cwSTM γ t).det := Matrix.det_submatrix_equiv_self cwDetEquiv (cwSTM γ t)
  rw [← hdet_eq]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.toBlocks₁₁ M
  let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.toBlocks₂₁ M
  let D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.toBlocks₂₂ M
  have hB : Matrix.toBlocks₁₂ M = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.toBlocks₁₂, cwDetEquiv, cwDetToFun, cwSTM_apply, cwPhiRR_apply,
        cwPhiRV_apply, cwPhiVR_apply, cwPhiVV_apply]
  have hM : M = Matrix.fromBlocks A 0 C D := by
    rw [← hB]
    exact (Matrix.fromBlocks_toBlocks M).symm
  rw [hM, Matrix.det_fromBlocks_zero₁₂]
  have hsin2 : Real.sin (γ * t) ^ 2 = 1 - Real.cos (γ * t) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (γ * t)]
  have hA : A.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [A, Matrix.toBlocks₁₁, Matrix.of_apply, M, Matrix.submatrix_apply, Equiv.coe_fn_mk,
      cwDetEquiv, cwDetToFun, Sum.elim_inl, cwSTM_apply, cwPhiRR_apply, cwPhiRV_apply,
      cwPhiVR_apply, cwPhiVV_apply]
    dsimp
    field_simp [hγ]
    ring_nf
    rw [hsin2]
    ring
  have hD : D.det = 1 := by
    rw [Matrix.det_fin_three]
    simp only [D, Matrix.toBlocks₂₂, Matrix.of_apply, M, Matrix.submatrix_apply, Equiv.coe_fn_mk,
      cwDetEquiv, cwDetToFun, Sum.elim_inr, cwSTM_apply, cwPhiRR_apply, cwPhiRV_apply,
      cwPhiVR_apply, cwPhiVV_apply]
    dsimp
    field_simp [hγ]
    ring_nf
    rw [hsin2]
    ring
  rw [hA, hD, mul_one]

end FundamentalIdentities

/-! ### Continuous electric-thrust ZOH control matrix and sampled-data trajectory -/

section ControlDiscretization

/-- Continuous electric-thrust input matrix $B_{\mathrm{in}}(m_s) =
\begin{bmatrix} 0_3 \\ I_3 / m_s \end{bmatrix}$ for spacecraft mass $m_s$. -/
noncomputable def cwThrustInputMat (m_s : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i.val = j.val + 3 then m_s⁻¹ else 0

/-- Definitional characterization of `Dynamics.cwThrustInputMat`. -/
theorem cwThrustInputMat_def (m_s : ℝ) :
    cwThrustInputMat m_s = Matrix.of fun i j ↦ if i.val = j.val + 3 then m_s⁻¹ else 0 := rfl

/-- Entrywise evaluation of `Dynamics.cwThrustInputMat`. -/
@[simp, grind =]
lemma cwThrustInputMat_apply (m_s : ℝ) (i : Fin 6) (j : Fin 3) :
    cwThrustInputMat m_s i j = if i.val = j.val + 3 then m_s⁻¹ else 0 := rfl

/-- Multiplying `Dynamics.cwSTM` on the right by `Dynamics.cwThrustInputMat` selects the
velocity-input columns scaled by $m_s^{-1}$. -/
lemma cwSTM_mul_cwThrustInputMat_apply (γ m_s t : ℝ) (i : Fin 6) (j : Fin 3) :
    (cwSTM γ t * cwThrustInputMat m_s) i j = cwSTM γ t i (Fin.natAdd 3 j) * m_s⁻¹ := by
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_six, Fin.natAdd]

/-- Entrywise continuity of the control integrand $\theta \mapsto
\Phi_{\mathrm{CW}}(\gamma, \theta) B_{\mathrm{in}}(m_s)$. -/
theorem continuous_cwSTM_mul_cwThrustInputMat_entry (γ m_s : ℝ) (i : Fin 6) (j : Fin 3) :
    Continuous (fun θ ↦ (cwSTM γ θ * cwThrustInputMat m_s) i j) := by
  simp_rw [cwSTM_mul_cwThrustInputMat_apply]
  exact (continuous_cwSTM_entry γ i (Fin.natAdd 3 j)).mul continuous_const

/-- Zero-order-hold (ZOH) electric-thrust control matrix
$B_{\mathrm{CW}}(\gamma, m_s, \Delta t) =
\int_0^{\Delta t} \Phi_{\mathrm{CW}}(\gamma, \theta) B_{\mathrm{in}}(m_s)\, d\theta$,
defined entrywise via `intervalIntegral`. -/
noncomputable def cwControlMat (γ m_s Δt : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ ∫ θ in (0 : ℝ)..Δt, (cwSTM γ θ * cwThrustInputMat m_s) i j

/-- Definitional characterization of `Dynamics.cwControlMat`. -/
theorem cwControlMat_def (γ m_s Δt : ℝ) :
    cwControlMat γ m_s Δt =
      Matrix.of fun i j ↦ ∫ θ in (0 : ℝ)..Δt, (cwSTM γ θ * cwThrustInputMat m_s) i j := rfl

/-- Entrywise evaluation of `Dynamics.cwControlMat`. -/
@[simp, grind =]
lemma cwControlMat_apply (γ m_s Δt : ℝ) (i : Fin 6) (j : Fin 3) :
    cwControlMat γ m_s Δt i j = ∫ θ in (0 : ℝ)..Δt, (cwSTM γ θ * cwThrustInputMat m_s) i j := rfl

/-- Over a zero sample interval, `Dynamics.cwControlMat` is the zero matrix. -/
@[simp]
theorem cwControlMat_zero (γ m_s : ℝ) : cwControlMat γ m_s 0 = 0 := by
  ext i j
  simp

/-- Closed-form trigonometric expression for the ZOH Clohessy–Wiltshire electric-thrust control
matrix for nonzero orbital rate $\gamma$. -/
noncomputable def cwControlClosedForm (γ m_s Δt : ℝ) : Matrix (Fin 6) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 ∧ j.val = 0 then (1 - Real.cos (γ * Δt)) / (m_s * γ ^ 2)
    else if i.val = 0 ∧ j.val = 1 then 2 * (γ * Δt - Real.sin (γ * Δt)) / (m_s * γ ^ 2)
    else if i.val = 1 ∧ j.val = 0 then 2 * (Real.sin (γ * Δt) - γ * Δt) / (m_s * γ ^ 2)
    else if i.val = 1 ∧ j.val = 1 then
      (8 * (1 - Real.cos (γ * Δt)) - 3 * (γ * Δt) ^ 2) / (2 * m_s * γ ^ 2)
    else if i.val = 2 ∧ j.val = 2 then (1 - Real.cos (γ * Δt)) / (m_s * γ ^ 2)
    else if i.val = 3 ∧ j.val = 0 then Real.sin (γ * Δt) / (m_s * γ)
    else if i.val = 3 ∧ j.val = 1 then 2 * (1 - Real.cos (γ * Δt)) / (m_s * γ)
    else if i.val = 4 ∧ j.val = 0 then 2 * (Real.cos (γ * Δt) - 1) / (m_s * γ)
    else if i.val = 4 ∧ j.val = 1 then (4 * Real.sin (γ * Δt) - 3 * (γ * Δt)) / (m_s * γ)
    else if i.val = 5 ∧ j.val = 2 then Real.sin (γ * Δt) / (m_s * γ)
    else 0

/-- Definitional characterization of `Dynamics.cwControlClosedForm`. -/
theorem cwControlClosedForm_def (γ m_s Δt : ℝ) :
    cwControlClosedForm γ m_s Δt = Matrix.of fun i j ↦
      if i.val = 0 ∧ j.val = 0 then (1 - Real.cos (γ * Δt)) / (m_s * γ ^ 2)
      else if i.val = 0 ∧ j.val = 1 then 2 * (γ * Δt - Real.sin (γ * Δt)) / (m_s * γ ^ 2)
      else if i.val = 1 ∧ j.val = 0 then 2 * (Real.sin (γ * Δt) - γ * Δt) / (m_s * γ ^ 2)
      else if i.val = 1 ∧ j.val = 1 then
        (8 * (1 - Real.cos (γ * Δt)) - 3 * (γ * Δt) ^ 2) / (2 * m_s * γ ^ 2)
      else if i.val = 2 ∧ j.val = 2 then (1 - Real.cos (γ * Δt)) / (m_s * γ ^ 2)
      else if i.val = 3 ∧ j.val = 0 then Real.sin (γ * Δt) / (m_s * γ)
      else if i.val = 3 ∧ j.val = 1 then 2 * (1 - Real.cos (γ * Δt)) / (m_s * γ)
      else if i.val = 4 ∧ j.val = 0 then 2 * (Real.cos (γ * Δt) - 1) / (m_s * γ)
      else if i.val = 4 ∧ j.val = 1 then (4 * Real.sin (γ * Δt) - 3 * (γ * Δt)) / (m_s * γ)
      else if i.val = 5 ∧ j.val = 2 then Real.sin (γ * Δt) / (m_s * γ)
      else 0 := rfl

/-- Entrywise evaluation of `Dynamics.cwControlClosedForm`. -/
@[simp, grind =]
lemma cwControlClosedForm_apply (γ m_s Δt : ℝ) (i : Fin 6) (j : Fin 3) :
    cwControlClosedForm γ m_s Δt i j =
      if i.val = 0 ∧ j.val = 0 then (1 - Real.cos (γ * Δt)) / (m_s * γ ^ 2)
      else if i.val = 0 ∧ j.val = 1 then 2 * (γ * Δt - Real.sin (γ * Δt)) / (m_s * γ ^ 2)
      else if i.val = 1 ∧ j.val = 0 then 2 * (Real.sin (γ * Δt) - γ * Δt) / (m_s * γ ^ 2)
      else if i.val = 1 ∧ j.val = 1 then
        (8 * (1 - Real.cos (γ * Δt)) - 3 * (γ * Δt) ^ 2) / (2 * m_s * γ ^ 2)
      else if i.val = 2 ∧ j.val = 2 then (1 - Real.cos (γ * Δt)) / (m_s * γ ^ 2)
      else if i.val = 3 ∧ j.val = 0 then Real.sin (γ * Δt) / (m_s * γ)
      else if i.val = 3 ∧ j.val = 1 then 2 * (1 - Real.cos (γ * Δt)) / (m_s * γ)
      else if i.val = 4 ∧ j.val = 0 then 2 * (Real.cos (γ * Δt) - 1) / (m_s * γ)
      else if i.val = 4 ∧ j.val = 1 then (4 * Real.sin (γ * Δt) - 3 * (γ * Δt)) / (m_s * γ)
      else if i.val = 5 ∧ j.val = 2 then Real.sin (γ * Δt) / (m_s * γ)
      else 0 := rfl

private lemma integral_sin_mul {γ : ℝ} (hγ : γ ≠ 0) (Δt : ℝ) :
    ∫ θ in (0 : ℝ)..Δt, Real.sin (γ * θ) = (1 - Real.cos (γ * Δt)) / γ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ ↦ -Real.cos (γ * θ) / γ) (f' := fun θ ↦ Real.sin (γ * θ))
    (a := 0) (b := Δt)
    (fun θ _ ↦ ((hasDerivAt_cos_mul γ θ).neg.div_const γ).congr_deriv (by field_simp [hγ]))
    ((by fun_prop : Continuous fun θ ↦ Real.sin (γ * θ)).intervalIntegrable 0 Δt)
  rw [h]
  simp only [mul_zero, Real.cos_zero]
  ring

private lemma integral_cos_mul {γ : ℝ} (hγ : γ ≠ 0) (Δt : ℝ) :
    ∫ θ in (0 : ℝ)..Δt, Real.cos (γ * θ) = Real.sin (γ * Δt) / γ := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ ↦ Real.sin (γ * θ) / γ) (f' := fun θ ↦ Real.cos (γ * θ))
    (a := 0) (b := Δt)
    (fun θ _ ↦ ((hasDerivAt_sin_mul γ θ).div_const γ).congr_deriv (by field_simp [hγ]))
    ((by fun_prop : Continuous fun θ ↦ Real.cos (γ * θ)).intervalIntegrable 0 Δt)
  rw [h]
  simp only [mul_zero, Real.sin_zero]
  ring

private lemma integral_id_zero (Δt : ℝ) :
    ∫ θ in (0 : ℝ)..Δt, θ = Δt ^ 2 / 2 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun θ ↦ θ ^ 2 / 2) (f' := fun θ ↦ θ)
    (a := 0) (b := Δt)
    (fun θ _ ↦ ((hasDerivAt_pow 2 θ).div_const 2).congr_deriv (by ring))
    (continuous_id.intervalIntegrable 0 Δt)
  rw [h]
  ring

/-- Exact closed-form trigonometric evaluation of the ZOH electric-thrust control matrix:
for $\gamma \neq 0$, `Dynamics.cwControlMat γ m_s Δt = Dynamics.cwControlClosedForm γ m_s Δt`. -/
theorem cwControlMat_eq_closedForm {γ : ℝ} (hγ : γ ≠ 0) (m_s Δt : ℝ) :
    cwControlMat γ m_s Δt = cwControlClosedForm γ m_s Δt := by
  ext i j
  rw [cwControlMat_apply]
  simp_rw [cwSTM_mul_cwThrustInputMat_apply, intervalIntegral.integral_mul_const]
  have hsin := integral_sin_mul hγ Δt
  have hcos := integral_cos_mul hγ Δt
  have hid := integral_id_zero Δt
  have h1 : IntervalIntegrable (fun θ ↦ Real.sin (γ * θ)) MeasureTheory.volume 0 Δt :=
    (by fun_prop : Continuous fun θ ↦ Real.sin (γ * θ)).intervalIntegrable 0 Δt
  have h2 : IntervalIntegrable (fun θ ↦ Real.cos (γ * θ)) MeasureTheory.volume 0 Δt :=
    (by fun_prop : Continuous fun θ ↦ Real.cos (γ * θ)).intervalIntegrable 0 Δt
  have h3 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 Δt :=
    continuous_const.intervalIntegrable 0 Δt
  have h4 : IntervalIntegrable (fun θ : ℝ ↦ γ * θ) MeasureTheory.volume 0 Δt :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 Δt
  fin_cases i <;> fin_cases j <;>
    simp only [cwSTM_apply, cwPhiRV_apply, cwPhiVV_apply, cwControlClosedForm_apply,
      Fin.natAdd] <;>
    dsimp <;>
    try simp only [intervalIntegral.integral_zero, zero_mul]
  · rw [intervalIntegral.integral_div, hsin]
    by_cases hm : m_s = 0
    · subst hm; simp
    · field_simp [hγ, hm]
  · simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_sub h3 h2, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one, hcos]
    by_cases hm : m_s = 0
    · subst hm; simp
    · field_simp [hγ, hm]
  · simp_rw [mul_div_assoc]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
      intervalIntegral.integral_sub h2 h3, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, mul_one, hcos]
    by_cases hm : m_s = 0
    · subst hm; simp
    · field_simp [hγ, hm]
  · rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub (h1.const_mul 4) (h4.const_mul 3),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hsin, hid]
    by_cases hm : m_s = 0
    · subst hm; simp
    · field_simp [hγ, hm]; ring
  · rw [intervalIntegral.integral_div, hsin]
    by_cases hm : m_s = 0
    · subst hm; simp
    · field_simp [hγ, hm]
  · rw [hcos]
    by_cases hm : m_s = 0
    · subst hm; simp
    · field_simp [hγ, hm]
  · rw [intervalIntegral.integral_const_mul, hsin]
    by_cases hm : m_s = 0
    · subst hm; simp
    · field_simp [hγ, hm]
  · rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, hsin]
    by_cases hm : m_s = 0
    · subst hm; simp
    · field_simp [hγ, hm]; ring
  · rw [intervalIntegral.integral_sub (h2.const_mul 4) (continuous_const.intervalIntegrable 0 Δt),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, hcos]
    by_cases hm : m_s = 0
    · subst hm; simp
    · field_simp [hγ, hm]
  · rw [hcos]
    by_cases hm : m_s = 0
    · subst hm; simp
    · field_simp [hγ, hm]

/-- Equivalence between the variation-of-constants integral over $[t_0, t_0 + \Delta t]$ and
`Dynamics.cwControlMat` via the affine substitution $\theta \mapsto t_0 + \Delta t - \theta$. -/
theorem cwVariationOfConstants_eq_cwControlMat (γ m_s t₀ Δt : ℝ) (i : Fin 6) (j : Fin 3) :
    (∫ θ in t₀..(t₀ + Δt), (cwSTM γ (t₀ + Δt - θ) * cwThrustInputMat m_s) i j) =
      cwControlMat γ m_s Δt i j := by
  have h := intervalIntegral.integral_comp_sub_left
    (f := fun s ↦ (cwSTM γ s * cwThrustInputMat m_s) i j) (a := t₀) (b := t₀ + Δt) (t₀ + Δt)
  simpa [cwControlMat_apply] using h

/-- Fundamental generator–control identity: for $\gamma \neq 0$,
$A_{\mathrm{CW}}(\gamma) B_{\mathrm{CW}}(\gamma, m_s, \Delta t) + B_{\mathrm{in}}(m_s) =
\Phi_{\mathrm{CW}}(\gamma, \Delta t) B_{\mathrm{in}}(m_s)$. -/
theorem cwGenerator_mul_cwControlMat_add {γ : ℝ} (hγ : γ ≠ 0) (m_s Δt : ℝ) :
    cwGenerator γ * cwControlMat γ m_s Δt + cwThrustInputMat m_s =
      cwSTM γ Δt * cwThrustInputMat m_s := by
  rw [cwControlMat_eq_closedForm hγ]
  ext i j
  rw [Matrix.add_apply]
  have hmulL : (cwGenerator γ * cwControlClosedForm γ m_s Δt) i j =
      if i.val = 0 then cwControlClosedForm γ m_s Δt 3 j
      else if i.val = 1 then cwControlClosedForm γ m_s Δt 4 j
      else if i.val = 2 then cwControlClosedForm γ m_s Δt 5 j
      else if i.val = 3 then 3 * γ ^ 2 * cwControlClosedForm γ m_s Δt 0 j +
          2 * γ * cwControlClosedForm γ m_s Δt 4 j
      else if i.val = 4 then -(2 * γ) * cwControlClosedForm γ m_s Δt 3 j
      else -(γ ^ 2) * cwControlClosedForm γ m_s Δt 2 j := by
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_six, cwGenerator_apply]
  rw [hmulL, cwSTM_mul_cwThrustInputMat_apply]
  by_cases hm : m_s = 0
  · subst hm
    fin_cases i <;> fin_cases j <;>
      simp [cwControlClosedForm_apply, cwThrustInputMat_apply, cwSTM_apply, cwPhiRV_apply,
        cwPhiVV_apply, Fin.natAdd]
  · fin_cases i <;> fin_cases j <;>
      simp [cwControlClosedForm_apply, cwThrustInputMat_apply, cwSTM_apply, cwPhiRV_apply,
        cwPhiVV_apply, Fin.natAdd] <;>
      field_simp [hγ, hm] <;>
      ring

/-- **Sampled-data ZOH trajectory theorem**: if $x : \mathbb{R} \to \mathbb{R}^6$ solves the
Clohessy–Wiltshire ODE $\dot{x}(s) = A_{\mathrm{CW}}(\gamma) x(s) + B_{\mathrm{in}}(m_s) u$
under constant thrust $u \in \mathbb{R}^3$ on $\mathrm{uIcc}(t_0, t_0 + \Delta t)$ with
$\gamma \neq 0$, then
$x(t_0 + \Delta t) = \Phi_{\mathrm{CW}}(\gamma, \Delta t) x(t_0) +
B_{\mathrm{CW}}(\gamma, m_s, \Delta t) u$. -/
theorem cw_sampled_data_trajectory {γ : ℝ} (hγ : γ ≠ 0) {x : ℝ → Fin 6 → ℝ}
    {m_s t₀ Δt : ℝ} {u : Fin 3 → ℝ}
    (hode : ∀ s ∈ Set.uIcc t₀ (t₀ + Δt),
      HasDerivAt x (cwGenerator γ *ᵥ x s + cwThrustInputMat m_s *ᵥ u) s) :
    x (t₀ + Δt) = cwSTM γ Δt *ᵥ x t₀ + cwControlMat γ m_s Δt *ᵥ u := by
  funext i
  have hderiv : ∀ s ∈ Set.uIcc t₀ (t₀ + Δt),
      HasDerivAt (fun τ ↦ (cwSTM γ (t₀ + Δt - τ) *ᵥ x τ) i)
        (((cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) *ᵥ u) i) s := by
    intro s hs
    have h1 := hasDerivAt_cwSTM_sub_mulVec hγ (T := t₀ + Δt) (hode s hs)
    rw [add_sub_cancel_left, Matrix.mulVec_mulVec] at h1
    exact hasDerivAt_pi.mp h1 i
  have hint_term : ∀ j : Fin 3,
      IntervalIntegrable
        (fun s ↦ (cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) i j * u j)
        MeasureTheory.volume t₀ (t₀ + Δt) := by
    intro j
    have hcont : Continuous (fun s ↦ (cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) i j * u j) :=
      ((continuous_cwSTM_mul_cwThrustInputMat_entry γ m_s i j).comp
        (continuous_const.sub continuous_id)).mul continuous_const
    exact hcont.intervalIntegrable t₀ (t₀ + Δt)
  have hint : IntervalIntegrable
      (fun s ↦ ((cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) *ᵥ u) i)
      MeasureTheory.volume t₀ (t₀ + Δt) := by
    have h01 : IntervalIntegrable
        (fun s ↦ (cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) i 0 * u 0 +
          (cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) i 1 * u 1)
        MeasureTheory.volume t₀ (t₀ + Δt) :=
      (hint_term 0).add (hint_term 1)
    have hsum : IntervalIntegrable
        (fun s ↦ (cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) i 0 * u 0 +
          (cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) i 1 * u 1 +
          (cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) i 2 * u 2)
        MeasureTheory.volume t₀ (t₀ + Δt) :=
      h01.add (hint_term 2)
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using hsum
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlhs : (cwSTM γ (t₀ + Δt - (t₀ + Δt)) *ᵥ x (t₀ + Δt)) i -
      (cwSTM γ (t₀ + Δt - t₀) *ᵥ x t₀) i =
      x (t₀ + Δt) i - (cwSTM γ Δt *ᵥ x t₀) i := by
    simp [cwSTM_zero]
  have hrhs : (∫ s in t₀..(t₀ + Δt), ((cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) *ᵥ u) i) =
      (cwControlMat γ m_s Δt *ᵥ u) i := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have h01 : IntervalIntegrable
        (fun s ↦ (cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) i 0 * u 0 +
          (cwSTM γ (t₀ + Δt - s) * cwThrustInputMat m_s) i 1 * u 1)
        MeasureTheory.volume t₀ (t₀ + Δt) :=
      (hint_term 0).add (hint_term 1)
    rw [intervalIntegral.integral_add h01 (hint_term 2),
      intervalIntegral.integral_add (hint_term 0) (hint_term 1),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const,
      intervalIntegral.integral_mul_const, cwVariationOfConstants_eq_cwControlMat,
      cwVariationOfConstants_eq_cwControlMat, cwVariationOfConstants_eq_cwControlMat]
  rw [hlhs, hrhs] at hftc
  rw [Pi.add_apply]
  linarith

/-- Existence of the continuous-time constant-thrust Clohessy–Wiltshire trajectory: for
$\gamma \neq 0$, $x(t) = \Phi_{\mathrm{CW}}(\gamma, t - t_0) x_0 +
B_{\mathrm{CW}}(\gamma, m_s, t - t_0) u$ satisfies $x(t_0) = x_0$ and solves
$\dot{x}(t) = A_{\mathrm{CW}}(\gamma) x(t) + B_{\mathrm{in}}(m_s) u$ for all $t \in \mathbb{R}$. -/
theorem hasDerivAt_cwSampledTrajectory {γ : ℝ} (hγ : γ ≠ 0) (m_s t₀ : ℝ)
    (x₀ : Fin 6 → ℝ) (u : Fin 3 → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ cwSTM γ (s - t₀) *ᵥ x₀ + cwControlMat γ m_s (s - t₀) *ᵥ u)
      (cwGenerator γ *ᵥ (cwSTM γ (t - t₀) *ᵥ x₀ + cwControlMat γ m_s (t - t₀) *ᵥ u) +
        cwThrustInputMat m_s *ᵥ u) t := by
  have hshift : HasDerivAt (fun s ↦ s - t₀) (1 : ℝ) t :=
    (hasDerivAt_id t).sub_const t₀
  have h1 : HasDerivAt (fun s ↦ cwSTM γ (s - t₀) *ᵥ x₀)
      ((cwGenerator γ * cwSTM γ (t - t₀)) *ᵥ x₀) t := by
    have hcomp := HasDerivAt.scomp t (hasDerivAt_cwSTM_mulVec hγ x₀ (t - t₀)) hshift
    simpa [Function.comp_def] using hcomp
  have h2 : HasDerivAt (fun s ↦ cwControlMat γ m_s (s - t₀) *ᵥ u)
      ((cwSTM γ (t - t₀) * cwThrustInputMat m_s) *ᵥ u) t := by
    rw [hasDerivAt_pi]
    intro i
    have hterm : ∀ j : Fin 3,
        HasDerivAt (fun s ↦ cwControlMat γ m_s (s - t₀) i j * u j)
          ((cwSTM γ (t - t₀) * cwThrustInputMat m_s) i j * u j) t := by
      intro j
      have hint_d : HasDerivAt
          (fun τ ↦ ∫ θ in (0 : ℝ)..τ, (cwSTM γ θ * cwThrustInputMat m_s) i j)
          ((cwSTM γ (t - t₀) * cwThrustInputMat m_s) i j) (t - t₀) :=
        intervalIntegral.integral_hasDerivAt_right
          ((continuous_cwSTM_mul_cwThrustInputMat_entry γ m_s i j).intervalIntegrable _ _)
          ((continuous_cwSTM_mul_cwThrustInputMat_entry γ m_s i j).stronglyMeasurableAtFilter _ _)
          (continuous_cwSTM_mul_cwThrustInputMat_entry γ m_s i j).continuousAt
      have hcomp : HasDerivAt (fun s ↦ cwControlMat γ m_s (s - t₀) i j)
          ((cwSTM γ (t - t₀) * cwThrustInputMat m_s) i j) t := by
        simpa [cwControlMat_apply, Function.comp_def] using HasDerivAt.comp t hint_d hshift
      exact hcomp.mul_const (u j)
    simpa [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum fun j _ ↦ hterm j
  refine (h1.add h2).congr_deriv ?_
  rw [← cwGenerator_mul_cwControlMat_add hγ m_s (t - t₀), Matrix.add_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  abel

end ControlDiscretization

/-! ### Full column rank, injectivity, and sharpness witnesses -/

section InjectivityAndWitnesses

private lemma sin_sub_mul_cos_pos {θ : ℝ} (hθ₀ : 0 < θ) (hθ : θ < Real.pi) :
    0 < Real.sin θ - θ * Real.cos θ := by
  let f : ℝ → ℝ := fun s ↦ Real.sin s - s * Real.cos s
  have hderiv : ∀ s : ℝ, HasDerivAt f (s * Real.sin s) s := by
    intro s
    have h1 := Real.hasDerivAt_sin s
    have h2 := (hasDerivAt_id s).mul (Real.hasDerivAt_cos s)
    exact (h1.sub h2).congr_deriv (by simp)
  have hmono : StrictMonoOn f (Set.Icc 0 θ) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 θ)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt) fun s hs ↦ ?_
    rw [interior_Icc] at hs
    rw [(hderiv s).deriv]
    exact mul_pos hs.1 (Real.sin_pos_of_pos_of_lt_pi hs.1 (lt_trans hs.2 hθ))
  have hlt := hmono (Set.left_mem_Icc.mpr hθ₀.le) (Set.right_mem_Icc.mpr hθ₀.le) hθ₀
  simpa [f] using hlt

private lemma cwControlDet2D_pos {w : ℝ} (hw₀ : 0 < w) (hw : w < 2 * Real.pi) :
    0 < 8 * (1 - Real.cos w) - 3 * w * Real.sin w := by
  have hθ₀ : 0 < w / 2 := by linarith
  have hθ : w / 2 < Real.pi := by linarith
  have hsin : 0 < Real.sin (w / 2) := Real.sin_pos_of_pos_of_lt_pi hθ₀ hθ
  have haux : 0 < Real.sin (w / 2) - (w / 2) * Real.cos (w / 2) :=
    sin_sub_mul_cos_pos hθ₀ hθ
  have hfactor : 8 * (1 - Real.cos w) - 3 * w * Real.sin w =
      4 * Real.sin (w / 2) * (Real.sin (w / 2) + 3 * (Real.sin (w / 2) -
        (w / 2) * Real.cos (w / 2))) := by
    have h1 : Real.cos w = 1 - 2 * Real.sin (w / 2) ^ 2 := by
      have hc := Real.cos_two_mul' (w / 2)
      have hsq := Real.sin_sq_add_cos_sq (w / 2)
      have hw2 : 2 * (w / 2) = w := by ring
      rw [hw2] at hc
      linarith
    have h2 : Real.sin w = 2 * Real.sin (w / 2) * Real.cos (w / 2) := by
      have hs := Real.sin_two_mul (w / 2)
      have hw2 : 2 * (w / 2) = w := by ring
      rwa [hw2] at hs
    rw [h1, h2]
    ring
  rw [hfactor]
  positivity

private lemma cwControlDet2D_pos_of_abs {w : ℝ} (hw₀ : 0 < |w|) (hw : |w| < 2 * Real.pi) :
    0 < 8 * (1 - Real.cos w) - 3 * w * Real.sin w := by
  rcases le_or_gt 0 w with h | h
  · rw [abs_of_nonneg h] at hw₀ hw
    exact cwControlDet2D_pos hw₀ hw
  · rw [abs_of_neg h] at hw₀ hw
    have := cwControlDet2D_pos hw₀ hw
    simpa [Real.cos_neg, Real.sin_neg] using this

private lemma one_sub_cos_pos_of_abs {w : ℝ} (hw₀ : 0 < |w|) (hw : |w| < 2 * Real.pi) :
    0 < 1 - Real.cos w := by
  have hθ₀ : 0 < |w| / 2 := by linarith
  have hθ : |w| / 2 < Real.pi := by linarith
  have hsin : 0 < Real.sin (|w| / 2) := Real.sin_pos_of_pos_of_lt_pi hθ₀ hθ
  have hcos_abs : Real.cos w = Real.cos |w| := by
    rcases le_or_gt 0 w with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Real.cos_neg]
  have h1 : 1 - Real.cos |w| = 2 * Real.sin (|w| / 2) ^ 2 := by
    have hc := Real.cos_two_mul' (|w| / 2)
    have hsq := Real.sin_sq_add_cos_sq (|w| / 2)
    have hw2 : 2 * (|w| / 2) = |w| := by ring
    rw [hw2] at hc
    linarith
  rw [hcos_abs, h1]
  positivity

/-- Injectivity of the ZOH electric-thrust control matrix `Dynamics.cwControlMat` whenever
$m_s \neq 0$ and $0 < |\gamma \Delta t| < 2\pi$ (covering both forward and backward sample times
and both orbital-rate signs). -/
theorem cwControlMat_mulVec_injective_of_abs {γ m_s Δt : ℝ} (hm : m_s ≠ 0)
    (hw₀ : 0 < |γ * Δt|) (hw : |γ * Δt| < 2 * Real.pi) :
    Function.Injective (cwControlMat γ m_s Δt).mulVec := by
  have hγ : γ ≠ 0 := by
    intro h
    simp [h] at hw₀
  change Function.Injective (cwControlMat γ m_s Δt).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [Matrix.mulVecLin_apply, cwControlMat_eq_closedForm hγ] at hu
  have hrow2 : (1 - Real.cos (γ * Δt)) / (m_s * γ ^ 2) * u 2 = 0 := by
    have h := congr_fun hu 2
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hrow3 : Real.sin (γ * Δt) / (m_s * γ) * u 0 +
      2 * (1 - Real.cos (γ * Δt)) / (m_s * γ) * u 1 = 0 := by
    have h := congr_fun hu 3
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have hrow4 : 2 * (Real.cos (γ * Δt) - 1) / (m_s * γ) * u 0 +
      (4 * Real.sin (γ * Δt) - 3 * (γ * Δt)) / (m_s * γ) * u 1 = 0 := by
    have h := congr_fun hu 4
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using h
  have h1c : 1 - Real.cos (γ * Δt) ≠ 0 := (one_sub_cos_pos_of_abs hw₀ hw).ne'
  have hd : 8 * (1 - Real.cos (γ * Δt)) - 3 * (γ * Δt) * Real.sin (γ * Δt) ≠ 0 :=
    (cwControlDet2D_pos_of_abs hw₀ hw).ne'
  have hu2 : u 2 = 0 := by
    have hcoeff : (1 - Real.cos (γ * Δt)) / (m_s * γ ^ 2) ≠ 0 :=
      div_ne_zero h1c (mul_ne_zero hm (pow_ne_zero 2 hγ))
    exact (mul_eq_zero.mp hrow2).resolve_left hcoeff
  have h3' : Real.sin (γ * Δt) * u 0 + 2 * (1 - Real.cos (γ * Δt)) * u 1 = 0 := by
    have hmg : m_s * γ ≠ 0 := mul_ne_zero hm hγ
    have := congr_arg (· * (m_s * γ)) hrow3
    field_simp [hmg] at this
    linarith
  have h4' : 2 * (Real.cos (γ * Δt) - 1) * u 0 +
      (4 * Real.sin (γ * Δt) - 3 * (γ * Δt)) * u 1 = 0 := by
    have hmg : m_s * γ ≠ 0 := mul_ne_zero hm hγ
    have := congr_arg (· * (m_s * γ)) hrow4
    field_simp [hmg] at this
    linarith
  have htrig := Real.sin_sq_add_cos_sq (γ * Δt)
  have hu0 : u 0 = 0 := by
    have hcomb : (8 * (1 - Real.cos (γ * Δt)) - 3 * (γ * Δt) * Real.sin (γ * Δt)) * u 0 = 0 := by
      have hlin := congr_arg₂ (fun a b ↦ (4 * Real.sin (γ * Δt) - 3 * (γ * Δt)) * a -
        2 * (1 - Real.cos (γ * Δt)) * b) h3' h4'
      linear_combination hlin - 4 * u 0 * htrig
    exact (mul_eq_zero.mp hcomb).resolve_left hd
  have hu1 : u 1 = 0 := by
    have hcomb : (8 * (1 - Real.cos (γ * Δt)) - 3 * (γ * Δt) * Real.sin (γ * Δt)) * u 1 = 0 := by
      have hlin := congr_arg₂ (fun a b ↦ Real.sin (γ * Δt) * b -
        2 * (Real.cos (γ * Δt) - 1) * a) h3' h4'
      linear_combination hlin - 4 * u 1 * htrig
    exact (mul_eq_zero.mp hcomb).resolve_left hd
  funext k
  fin_cases k
  · exact hu0
  · exact hu1
  · exact hu2

/-- Injectivity of `Dynamics.cwControlMat` on the positive sub-orbit regime
$0 < \gamma \Delta t < 2\pi$ with nonzero spacecraft mass $m_s \neq 0$. -/
theorem cwControlMat_mulVec_injective {γ m_s Δt : ℝ} (hm : m_s ≠ 0)
    (hw₀ : 0 < γ * Δt) (hw : γ * Δt < 2 * Real.pi) :
    Function.Injective (cwControlMat γ m_s Δt).mulVec :=
  cwControlMat_mulVec_injective_of_abs hm (by rwa [abs_of_pos hw₀]) (by rwa [abs_of_pos hw₀])

/-- Trivial kernel of `Dynamics.cwControlMat` for $m_s \neq 0$ and $0 < \gamma \Delta t < 2\pi$. -/
theorem ker_cwControlMat_mulVecLin {γ m_s Δt : ℝ} (hm : m_s ≠ 0)
    (hw₀ : 0 < γ * Δt) (hw : γ * Δt < 2 * Real.pi) :
    LinearMap.ker (cwControlMat γ m_s Δt).mulVecLin = ⊥ :=
  LinearMap.ker_eq_bot.mpr (cwControlMat_mulVec_injective hm hw₀ hw)

/-- Full column rank of `Dynamics.cwControlMat`: for $m_s \neq 0$ and
$0 < \gamma \Delta t < 2\pi$, $\mathrm{rank}(B_{\mathrm{CW}}(\gamma, m_s, \Delta t)) = 3$. -/
theorem rank_cwControlMat {γ m_s Δt : ℝ} (hm : m_s ≠ 0)
    (hw₀ : 0 < γ * Δt) (hw : γ * Δt < 2 * Real.pi) :
    (cwControlMat γ m_s Δt).rank = 3 := by
  rw [← Matrix.finrank_range_mulVecLin,
    LinearMap.finrank_range_of_inj (cwControlMat_mulVec_injective hm hw₀ hw)]
  simp

/-- Positive non-vacuity witness at the half-orbit $\gamma = 1$, $m_s = 1$, $\Delta t = \pi$:
even though the velocity-channel $z$-entry vanishes ($\sin \pi = 0$), the $6 \times 3$ control
matrix `Dynamics.cwControlMat` remains injective with full column rank $3$. -/
theorem witness_cwControlMat_injective_half_orbit :
    Function.Injective (cwControlMat 1 1 Real.pi).mulVec ∧
      (cwControlMat 1 1 Real.pi).rank = 3 := by
  have hw₀ : (0 : ℝ) < 1 * Real.pi := by linarith [Real.pi_pos]
  have hw : (1 : ℝ) * Real.pi < 2 * Real.pi := by linarith [Real.pi_pos]
  exact ⟨cwControlMat_mulVec_injective one_ne_zero hw₀ hw,
    rank_cwControlMat one_ne_zero hw₀ hw⟩

/-- Upper-endpoint sharpness witness: at a full orbital period $\Delta t = 2\pi / \gamma$
($\gamma \neq 0$), pure out-of-plane thrust $u = e_2 \neq 0$ lies in the kernel of
`Dynamics.cwControlMat`, so injectivity fails at $\gamma \Delta t = 2\pi$. -/
theorem witness_not_injective_cwControlMat_two_pi {γ : ℝ} (hγ : γ ≠ 0) (m_s : ℝ) :
    cwControlMat γ m_s (2 * Real.pi / γ) *ᵥ Pi.single 2 (1 : ℝ) = 0 ∧
      ¬ Function.Injective (cwControlMat γ m_s (2 * Real.pi / γ)).mulVec := by
  have hker : cwControlMat γ m_s (2 * Real.pi / γ) *ᵥ Pi.single 2 (1 : ℝ) = 0 := by
    rw [cwControlMat_eq_closedForm hγ]
    have hmul : γ * (2 * Real.pi / γ) = 2 * Real.pi := mul_div_cancel₀ _ hγ
    funext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hmul,
      Real.cos_two_pi, Real.sin_two_pi]
  refine ⟨hker, fun hinj ↦ ?_⟩
  have h0 : cwControlMat γ m_s (2 * Real.pi / γ) *ᵥ 0 = 0 := Matrix.mulVec_zero _
  have heq : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) = 0 := hinj (hker.trans h0.symm)
  have h1 : (1 : ℝ) = 0 := by simpa using congr_fun heq 2
  exact one_ne_zero h1

/-- Lower-endpoint sharpness witness: at zero sample time $\Delta t = 0$,
`Dynamics.cwControlMat` is identically zero and hence non-injective. -/
theorem witness_not_injective_cwControlMat_zero (γ m_s : ℝ) :
    ¬ Function.Injective (cwControlMat γ m_s 0).mulVec := by
  intro hinj
  have h1 : cwControlMat γ m_s 0 *ᵥ (Pi.single 0 (1 : ℝ)) = 0 := by
    rw [cwControlMat_zero, Matrix.zero_mulVec]
  have h0 : cwControlMat γ m_s 0 *ᵥ 0 = 0 := by
    rw [cwControlMat_zero, Matrix.zero_mulVec]
  have heq : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) = 0 := hinj (h1.trans h0.symm)
  have h2 : (1 : ℝ) = 0 := by simpa using congr_fun heq 0
  exact one_ne_zero h2

/-- Active non-vacuity witness for `Dynamics.cw_sampled_data_trajectory`: starting from zero
state under unit out-of-plane thrust $u = e_2$ over half an orbit ($\gamma = 1, m_s = 1,
\Delta t = \pi$), there exists a differentiable ODE solution whose terminal state is nonzero
($z(\pi) = 2$). -/
theorem witness_cw_sampled_data_trajectory :
    ∃ x : ℝ → Fin 6 → ℝ,
      x 0 = 0 ∧
      (∀ s ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt x (cwGenerator 1 *ᵥ x s + cwThrustInputMat 1 *ᵥ Pi.single 2 1) s) ∧
      x Real.pi = cwSTM 1 Real.pi *ᵥ x 0 + cwControlMat 1 1 Real.pi *ᵥ Pi.single 2 1 ∧
      x Real.pi 2 = 2 := by
  let u : Fin 3 → ℝ := Pi.single 2 1
  let x : ℝ → Fin 6 → ℝ := fun s ↦ cwSTM 1 (s - 0) *ᵥ 0 + cwControlMat 1 1 (s - 0) *ᵥ u
  have hx0 : x 0 = 0 := by simp [x]
  have hode : ∀ s ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt x (cwGenerator 1 *ᵥ x s + cwThrustInputMat 1 *ᵥ u) s :=
    fun s _ ↦ hasDerivAt_cwSampledTrajectory one_ne_zero 1 0 0 u s
  have hstep : x Real.pi = cwSTM 1 Real.pi *ᵥ x 0 + cwControlMat 1 1 Real.pi *ᵥ u := by
    have h0 : (0 : ℝ) + Real.pi = Real.pi := zero_add Real.pi
    have hode' : ∀ s ∈ Set.uIcc (0 : ℝ) (0 + Real.pi),
        HasDerivAt x (cwGenerator 1 *ᵥ x s + cwThrustInputMat 1 *ᵥ u) s := by
      simpa [h0] using hode
    have h := cw_sampled_data_trajectory one_ne_zero (t₀ := 0) (Δt := Real.pi) hode'
    simpa [h0] using h
  have hz : x Real.pi 2 = 2 := by
    rw [hstep, hx0, Matrix.mulVec_zero, zero_add, cwControlMat_eq_closedForm one_ne_zero]
    simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Real.cos_pi]
    norm_num
  exact ⟨x, hx0, hode, hstep, hz⟩

end InjectivityAndWitnesses

end Dynamics
