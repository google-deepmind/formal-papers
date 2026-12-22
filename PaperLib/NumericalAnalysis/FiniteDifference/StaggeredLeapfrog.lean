/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Positivity

/-!
# Staggered Leapfrog Time-Integration, Energy Conservation, and CFL Stability

Domain-agnostic matrix theory for staggered leapfrog (Yee / Virieux / Verlet-style) hyperbolic
time-stepping on finite index sets `ι₁` (velocity-like degrees of freedom) and `ι₂`
(pressure/stress-like degrees of freedom) coupled by a matrix `G : Matrix ι₁ ι₂ ℝ` with
symmetric mass matrices `Mv : Matrix ι₁ ι₁ ℝ` and `Mp : Matrix ι₂ ι₂ ℝ`, formalized
unconditionally under standard Lean axioms:

1. **Single-step and trajectory predicates (`PaperLib.NumericalAnalysis.IsStaggeredLeapfrogStep`,
   `PaperLib.NumericalAnalysis.IsStaggeredLeapfrogTrajectory`)**:
   the implicit/explicit mass-matrix leapfrog relation
   `Mv *ᵥ (vNext - vPrev) = dt • (G *ᵥ pCur)` and
   `Mp *ᵥ (pNext - pCur) = dt • (-(Gᵀ *ᵥ vNext) + s)`, together with explicit diagonal-weight
   stepping `PaperLib.NumericalAnalysis.staggeredLeapfrogStep` and proof that it satisfies the
   predicate whenever all diagonal entries are nonzero.
2. **Staggered discrete energy and exact forcing balance**:
   `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy Mv Mp v pCur pNext` defined as
   `(1/2) * (v ⬝ᵥ (Mv *ᵥ v) + pCur ⬝ᵥ (Mp *ᵥ pNext))`, proving the exact step-change identity
   `2 * (E_{n+1/2} - E_{n-1/2}) = dt * p_n ⬝ᵥ (s_n + s_{n-1})` for general symmetric `Mv, Mp`
   (`PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_step_eq`) and exact unforced conservation
   `E_{n+1/2} = E_{0+1/2}` (`PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_conserved`).
3. **Symmetric midpoint quadratic-form identity and CFL positive definiteness**:
   expressing `staggeredLeapfrogEnergy` identically as a quadratic form in `v_{n+1/2}` and
   `pMid = (1/2) • (p_n + p_{n+1})` via the Schur-complement matrix
   `Mv - (dt^2 / 4) • (G * MpInv * Gᵀ)`
   (`PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_eq_midpoint_form`), proving strict energy
   positivity and nonnegativity under the CFL condition
   `(Mv - (dt^2 / 4) • (G * MpInv * Gᵀ)).PosDef` and `Mp.PosDef`.
4. **In-place vs out-of-place update equivalence**:
   explicit proof (`PaperLib.NumericalAnalysis.staggeredLeapfrog_inPlace_eq_rhs`) that computing
   intermediate right-hand side arrays `(Rv, Rp)` versus updating `v` in place and then using the
   updated `v` to update `p` produces identical trajectories.

## Main definitions

* `PaperLib.NumericalAnalysis.IsStaggeredLeapfrogStep`: single-step staggered leapfrog relation.
* `PaperLib.NumericalAnalysis.IsStaggeredLeapfrogTrajectory`: multi-step staggered leapfrog
  trajectory predicate.
* `PaperLib.NumericalAnalysis.staggeredLeapfrogStepV`,
  `PaperLib.NumericalAnalysis.staggeredLeapfrogStepP`,
  `PaperLib.NumericalAnalysis.staggeredLeapfrogStep`,
  `PaperLib.NumericalAnalysis.staggeredLeapfrogTraj`: explicit diagonal-mass staggered leapfrog
  updates and trajectories.
* `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy`: staggered discrete energy functional.
* `PaperLib.NumericalAnalysis.staggeredLeapfrogRhsStep`,
  `PaperLib.NumericalAnalysis.staggeredLeapfrogRhsTraj`: out-of-place temporary-RHS updates and
  trajectories.

## Main results

* `PaperLib.NumericalAnalysis.isStaggeredLeapfrogStep_staggeredLeapfrogStep`,
  `PaperLib.NumericalAnalysis.isStaggeredLeapfrogTrajectory_staggeredLeapfrogTraj`: diagonal
  explicit schemes realize the abstract leapfrog step and trajectory predicates.
* `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_step_eq`,
  `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_step_eq_of_traj`,
  `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_conserved`: exact forced energy balance and
  unforced discrete energy conservation.
* `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_eq_midpoint_form`,
  `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_eq_midpoint_form_of_traj`,
  `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_nonneg_of_cfl`,
  `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_pos_of_cfl`: midpoint Schur-complement
  identity and CFL energy nonnegativity / strict positivity.
* `PaperLib.NumericalAnalysis.staggeredLeapfrog_inPlace_eq_rhs`,
  `PaperLib.NumericalAnalysis.staggeredLeapfrog_inPlace_traj_eq`: equivalence between in-place and
  temporary-RHS updates.

## References

* Gary C. Cohen, *Higher-Order Numerical Methods for Transient Wave Equations*, Springer, 2002,
  `doi:10.1007/978-3-662-04823-8`.
* Ernst Hairer, Christian Lubich, and Gerhard Wanner, *Geometric Numerical Integration*, Springer,
  2002, `doi:10.1007/978-3-662-05018-7`.
* Longfei Gao, Kevin Harms, *Half precision wave simulation*, arXiv:2310.00236 (2023) (source
  licensed under CC BY 4.0).

## Tags

staggered leapfrog, finite difference, energy conservation, CFL condition, Schur complement
-/

public section

open scoped BigOperators Matrix

namespace PaperLib.NumericalAnalysis

/-! ### 1. Staggered Leapfrog Scheme Predicates and Explicit Diagonal Stepper -/

section Scheme

/-- Single staggered leapfrog step with velocity mass matrix `Mv`, pressure mass matrix `Mp`,
spatial coupling matrix `G`, time step `dt`, and forcing `s`:
`Mv *ᵥ (vNext - vPrev) = dt • (G *ᵥ pCur)` and
`Mp *ᵥ (pNext - pCur) = dt • (-(Gᵀ *ᵥ vNext) + s)`. -/
@[expose]
def IsStaggeredLeapfrogStep {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (Mv : Matrix ι₁ ι₁ ℝ) (Mp : Matrix ι₂ ι₂ ℝ)
    (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ) (s : ι₂ → ℝ)
    (vPrev vNext : ι₁ → ℝ) (pCur pNext : ι₂ → ℝ) : Prop :=
  Mv *ᵥ (vNext - vPrev) = dt • (G *ᵥ pCur) ∧
    Mp *ᵥ (pNext - pCur) = dt • (-(Gᵀ *ᵥ vNext) + s)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.IsStaggeredLeapfrogStep`. -/
theorem isStaggeredLeapfrogStep_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (Mv : Matrix ι₁ ι₁ ℝ) (Mp : Matrix ι₂ ι₂ ℝ)
    (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ) (s : ι₂ → ℝ)
    (vPrev vNext : ι₁ → ℝ) (pCur pNext : ι₂ → ℝ) :
    IsStaggeredLeapfrogStep Mv Mp G dt s vPrev vNext pCur pNext =
      (Mv *ᵥ (vNext - vPrev) = dt • (G *ᵥ pCur) ∧
        Mp *ᵥ (pNext - pCur) = dt • (-(Gᵀ *ᵥ vNext) + s)) := rfl

/-- Characterization of `PaperLib.NumericalAnalysis.IsStaggeredLeapfrogStep`. -/
theorem isStaggeredLeapfrogStep_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (Mv : Matrix ι₁ ι₁ ℝ) (Mp : Matrix ι₂ ι₂ ℝ)
    (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ) (s : ι₂ → ℝ)
    (vPrev vNext : ι₁ → ℝ) (pCur pNext : ι₂ → ℝ) :
    IsStaggeredLeapfrogStep Mv Mp G dt s vPrev vNext pCur pNext ↔
      Mv *ᵥ (vNext - vPrev) = dt • (G *ᵥ pCur) ∧
        Mp *ᵥ (pNext - pCur) = dt • (-(Gᵀ *ᵥ vNext) + s) := Iff.rfl

/-- Multi-step staggered leapfrog trajectory predicate for sequences `v : ℕ → ι₁ → ℝ` and
`p : ℕ → ι₂ → ℝ` driven by forcing `s : ℕ → ι₂ → ℝ`, where `v n` represents the staggered
half-step velocity `v_{n-1/2}` and `p n` represents `p_n`. -/
@[expose]
def IsStaggeredLeapfrogTrajectory {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (Mv : Matrix ι₁ ι₁ ℝ) (Mp : Matrix ι₂ ι₂ ℝ)
    (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ) (s : ℕ → ι₂ → ℝ)
    (v : ℕ → ι₁ → ℝ) (p : ℕ → ι₂ → ℝ) : Prop :=
  ∀ n : ℕ, IsStaggeredLeapfrogStep Mv Mp G dt (s n) (v n) (v (n + 1)) (p n) (p (n + 1))

/-- Definitional expansion of `PaperLib.NumericalAnalysis.IsStaggeredLeapfrogTrajectory`. -/
theorem isStaggeredLeapfrogTrajectory_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (Mv : Matrix ι₁ ι₁ ℝ) (Mp : Matrix ι₂ ι₂ ℝ)
    (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ) (s : ℕ → ι₂ → ℝ)
    (v : ℕ → ι₁ → ℝ) (p : ℕ → ι₂ → ℝ) :
    IsStaggeredLeapfrogTrajectory Mv Mp G dt s v p =
      ∀ n : ℕ, IsStaggeredLeapfrogStep Mv Mp G dt (s n) (v n) (v (n + 1)) (p n) (p (n + 1)) := rfl

/-- Characterization of `PaperLib.NumericalAnalysis.IsStaggeredLeapfrogTrajectory`. -/
theorem isStaggeredLeapfrogTrajectory_iff {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (Mv : Matrix ι₁ ι₁ ℝ) (Mp : Matrix ι₂ ι₂ ℝ)
    (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ) (s : ℕ → ι₂ → ℝ)
    (v : ℕ → ι₁ → ℝ) (p : ℕ → ι₂ → ℝ) :
    IsStaggeredLeapfrogTrajectory Mv Mp G dt s v p ↔
      ∀ n : ℕ, IsStaggeredLeapfrogStep Mv Mp G dt (s n) (v n) (v (n + 1)) (p n) (p (n + 1)) :=
  Iff.rfl

/-- Explicit velocity update with diagonal mass weights `ρ : ι₁ → ℝ`:
`vNext i = vPrev i + dt * ((ρ i)⁻¹ * (G *ᵥ pCur) i)`. -/
@[expose]
noncomputable def staggeredLeapfrogStepV {ι₁ ι₂ : Type*} [Fintype ι₂]
    (ρ : ι₁ → ℝ) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ)
    (vPrev : ι₁ → ℝ) (pCur : ι₂ → ℝ) : ι₁ → ℝ :=
  vPrev + dt • fun i ↦ (ρ i)⁻¹ * (G *ᵥ pCur) i

/-- Definitional expansion of `PaperLib.NumericalAnalysis.staggeredLeapfrogStepV`. -/
theorem staggeredLeapfrogStepV_def {ι₁ ι₂ : Type*} [Fintype ι₂]
    (ρ : ι₁ → ℝ) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ)
    (vPrev : ι₁ → ℝ) (pCur : ι₂ → ℝ) :
    staggeredLeapfrogStepV ρ G dt vPrev pCur =
      vPrev + dt • fun i ↦ (ρ i)⁻¹ * (G *ᵥ pCur) i := rfl

/-- Componentwise formula for `PaperLib.NumericalAnalysis.staggeredLeapfrogStepV`. -/
@[simp, grind =]
theorem staggeredLeapfrogStepV_apply {ι₁ ι₂ : Type*} [Fintype ι₂]
    (ρ : ι₁ → ℝ) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ)
    (vPrev : ι₁ → ℝ) (pCur : ι₂ → ℝ) (i : ι₁) :
    staggeredLeapfrogStepV ρ G dt vPrev pCur i =
      vPrev i + dt * ((ρ i)⁻¹ * (G *ᵥ pCur) i) := rfl

/-- Explicit pressure update with diagonal mass weights `β : ι₂ → ℝ`:
`pNext j = pCur j + dt * ((β j)⁻¹ * (-(Gᵀ *ᵥ vNext) j + s j))`. -/
@[expose]
noncomputable def staggeredLeapfrogStepP {ι₁ ι₂ : Type*} [Fintype ι₁]
    (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ) (s : ι₂ → ℝ)
    (vNext : ι₁ → ℝ) (pCur : ι₂ → ℝ) : ι₂ → ℝ :=
  pCur + dt • fun j ↦ (β j)⁻¹ * (-(Gᵀ *ᵥ vNext) j + s j)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.staggeredLeapfrogStepP`. -/
theorem staggeredLeapfrogStepP_def {ι₁ ι₂ : Type*} [Fintype ι₁]
    (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ) (s : ι₂ → ℝ)
    (vNext : ι₁ → ℝ) (pCur : ι₂ → ℝ) :
    staggeredLeapfrogStepP β G dt s vNext pCur =
      pCur + dt • fun j ↦ (β j)⁻¹ * (-(Gᵀ *ᵥ vNext) j + s j) := rfl

/-- Componentwise formula for `PaperLib.NumericalAnalysis.staggeredLeapfrogStepP`. -/
@[simp, grind =]
theorem staggeredLeapfrogStepP_apply {ι₁ ι₂ : Type*} [Fintype ι₁]
    (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ) (s : ι₂ → ℝ)
    (vNext : ι₁ → ℝ) (pCur : ι₂ → ℝ) (j : ι₂) :
    staggeredLeapfrogStepP β G dt s vNext pCur j =
      pCur j + dt * ((β j)⁻¹ * (-(Gᵀ *ᵥ vNext) j + s j)) := rfl

/-- Combined single staggered leapfrog update returning `(vNext, pNext)`. -/
@[expose]
noncomputable def staggeredLeapfrogStep {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ρ : ι₁ → ℝ) (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ι₂ → ℝ) (vPrev : ι₁ → ℝ) (pCur : ι₂ → ℝ) :
    (ι₁ → ℝ) × (ι₂ → ℝ) :=
  let vNext := staggeredLeapfrogStepV ρ G dt vPrev pCur
  (vNext, staggeredLeapfrogStepP β G dt s vNext pCur)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.staggeredLeapfrogStep`. -/
theorem staggeredLeapfrogStep_def {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ρ : ι₁ → ℝ) (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ι₂ → ℝ) (vPrev : ι₁ → ℝ) (pCur : ι₂ → ℝ) :
    staggeredLeapfrogStep ρ β G dt s vPrev pCur =
      (staggeredLeapfrogStepV ρ G dt vPrev pCur,
        staggeredLeapfrogStepP β G dt s (staggeredLeapfrogStepV ρ G dt vPrev pCur) pCur) := rfl

/-- Explicit diagonal staggered leapfrog update satisfies `IsStaggeredLeapfrogStep` for
`Mv = Matrix.diagonal ρ` and `Mp = Matrix.diagonal β` whenever all weights `ρ i` and `β j` are
nonzero. -/
theorem isStaggeredLeapfrogStep_staggeredLeapfrogStep {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [DecidableEq ι₁] [DecidableEq ι₂]
    {ρ : ι₁ → ℝ} {β : ι₂ → ℝ} (hρ : ∀ i, ρ i ≠ 0) (hβ : ∀ j, β j ≠ 0) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ι₂ → ℝ) (vPrev : ι₁ → ℝ) (pCur : ι₂ → ℝ) :
    let step := staggeredLeapfrogStep ρ β G dt s vPrev pCur
    IsStaggeredLeapfrogStep (Matrix.diagonal ρ) (Matrix.diagonal β) G dt s
      vPrev step.1 pCur step.2 := by
  intro step
  refine ⟨?_, ?_⟩
  · ext i
    rw [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    change ρ i * (staggeredLeapfrogStepV ρ G dt vPrev pCur i - vPrev i) = dt * (G *ᵥ pCur) i
    rw [staggeredLeapfrogStepV_apply, add_sub_cancel_left]
    rw [mul_left_comm dt, ← mul_assoc, mul_inv_cancel₀ (hρ i), one_mul]
  · ext j
    rw [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply,
      Pi.neg_apply]
    change β j * (staggeredLeapfrogStepP β G dt s
        (staggeredLeapfrogStepV ρ G dt vPrev pCur) pCur j - pCur j) =
      dt * (-(Gᵀ *ᵥ staggeredLeapfrogStepV ρ G dt vPrev pCur) j + s j)
    rw [staggeredLeapfrogStepP_apply, add_sub_cancel_left]
    rw [mul_left_comm dt, ← mul_assoc, mul_inv_cancel₀ (hβ j), one_mul]

/-- Explicit staggered leapfrog trajectory generated recursively from initial values `(v₀, p₀)`. -/
@[expose]
noncomputable def staggeredLeapfrogTraj {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ρ : ι₁ → ℝ) (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ℕ → ι₂ → ℝ) (v₀ : ι₁ → ℝ) (p₀ : ι₂ → ℝ) :
    ℕ → (ι₁ → ℝ) × (ι₂ → ℝ)
  | 0 => (v₀, p₀)
  | n + 1 =>
    let cur := staggeredLeapfrogTraj ρ β G dt s v₀ p₀ n
    staggeredLeapfrogStep ρ β G dt (s n) cur.1 cur.2

/-- Initial value of `PaperLib.NumericalAnalysis.staggeredLeapfrogTraj`. -/
@[simp, grind =]
theorem staggeredLeapfrogTraj_zero {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ρ : ι₁ → ℝ) (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ℕ → ι₂ → ℝ) (v₀ : ι₁ → ℝ) (p₀ : ι₂ → ℝ) :
    staggeredLeapfrogTraj ρ β G dt s v₀ p₀ 0 = (v₀, p₀) := rfl

/-- Recursive step equation of `PaperLib.NumericalAnalysis.staggeredLeapfrogTraj`. -/
@[simp, grind =]
theorem staggeredLeapfrogTraj_succ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (ρ : ι₁ → ℝ) (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ℕ → ι₂ → ℝ) (v₀ : ι₁ → ℝ) (p₀ : ι₂ → ℝ) (n : ℕ) :
    staggeredLeapfrogTraj ρ β G dt s v₀ p₀ (n + 1) =
      staggeredLeapfrogStep ρ β G dt (s n)
        (staggeredLeapfrogTraj ρ β G dt s v₀ p₀ n).1
        (staggeredLeapfrogTraj ρ β G dt s v₀ p₀ n).2 := rfl

/-- The recursive trajectory `staggeredLeapfrogTraj` satisfies `IsStaggeredLeapfrogTrajectory`
for `Matrix.diagonal ρ` and `Matrix.diagonal β` whenever all weights are nonzero. -/
theorem isStaggeredLeapfrogTrajectory_staggeredLeapfrogTraj {ι₁ ι₂ : Type*} [Fintype ι₁]
    [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]
    {ρ : ι₁ → ℝ} {β : ι₂ → ℝ} (hρ : ∀ i, ρ i ≠ 0) (hβ : ∀ j, β j ≠ 0) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ℕ → ι₂ → ℝ) (v₀ : ι₁ → ℝ) (p₀ : ι₂ → ℝ) :
    IsStaggeredLeapfrogTrajectory (Matrix.diagonal ρ) (Matrix.diagonal β) G dt s
      (fun n ↦ (staggeredLeapfrogTraj ρ β G dt s v₀ p₀ n).1)
      (fun n ↦ (staggeredLeapfrogTraj ρ β G dt s v₀ p₀ n).2) := fun n ↦
  isStaggeredLeapfrogStep_staggeredLeapfrogStep hρ hβ G dt (s n)
    (staggeredLeapfrogTraj ρ β G dt s v₀ p₀ n).1
    (staggeredLeapfrogTraj ρ β G dt s v₀ p₀ n).2

end Scheme

/-! ### 2. Staggered Discrete Energy and Exact Conservation -/

section Energy

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Staggered discrete energy between staggered time levels:
`E(v, pCur, pNext) := (1 / 2) * (v ⬝ᵥ (Mv *ᵥ v) + pCur ⬝ᵥ (Mp *ᵥ pNext))`.
For a trajectory `(v, p)`,
`E_{n+1/2} = staggeredLeapfrogEnergy Mv Mp (v (n + 1)) (p n) (p (n + 1))`. -/
@[expose]
noncomputable def staggeredLeapfrogEnergy (Mv : Matrix ι₁ ι₁ ℝ) (Mp : Matrix ι₂ ι₂ ℝ)
    (v : ι₁ → ℝ) (pCur pNext : ι₂ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (dotProduct v (Mv *ᵥ v) + dotProduct pCur (Mp *ᵥ pNext))

/-- Definitional expansion of `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy`. -/
theorem staggeredLeapfrogEnergy_def (Mv : Matrix ι₁ ι₁ ℝ) (Mp : Matrix ι₂ ι₂ ℝ)
    (v : ι₁ → ℝ) (pCur pNext : ι₂ → ℝ) :
    staggeredLeapfrogEnergy Mv Mp v pCur pNext =
      (1 / 2 : ℝ) * (dotProduct v (Mv *ᵥ v) + dotProduct pCur (Mp *ᵥ pNext)) := rfl

private lemma dotProduct_mulVec_eq_transpose
    (G : Matrix ι₁ ι₂ ℝ) (x : ι₁ → ℝ) (y : ι₂ → ℝ) :
    dotProduct x (G *ᵥ y) = dotProduct y (Gᵀ *ᵥ x) := by
  rw [dotProduct_comm, ← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]

private lemma dotProduct_symm_mulVec {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (x y : ι → ℝ) :
    dotProduct x (M *ᵥ y) = dotProduct y (M *ᵥ x) := by
  rw [dotProduct_mulVec_eq_transpose, hM.eq]

/-- Exact single-step energy balance for two consecutive staggered leapfrog steps:
given steps `(v₀ → v₁, p₀ → p₁)` with forcing `s₀` and `(v₁ → v₂, p₁ → p₂)` with forcing `s₁`,
when `Mv.IsSymm` and `Mp.IsSymm`,
`2 * (E(v₂, p₁, p₂) - E(v₁, p₀, p₁)) = dt * (p₁ ⬝ᵥ (s₁ + s₀))`. -/
theorem staggeredLeapfrogEnergy_step_eq {Mv : Matrix ι₁ ι₁ ℝ} {Mp : Matrix ι₂ ι₂ ℝ}
    (hMv : Mv.IsSymm) (hMp : Mp.IsSymm) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ)
    {s₀ s₁ : ι₂ → ℝ} {v₀ v₁ v₂ : ι₁ → ℝ} {p₀ p₁ p₂ : ι₂ → ℝ}
    (hStep0 : IsStaggeredLeapfrogStep Mv Mp G dt s₀ v₀ v₁ p₀ p₁)
    (hStep1 : IsStaggeredLeapfrogStep Mv Mp G dt s₁ v₁ v₂ p₁ p₂) :
    2 * (staggeredLeapfrogEnergy Mv Mp v₂ p₁ p₂ - staggeredLeapfrogEnergy Mv Mp v₁ p₀ p₁) =
      dt * dotProduct p₁ (s₁ + s₀) := by
  rcases hStep0 with ⟨_, hp0⟩
  rcases hStep1 with ⟨hv1, hp1⟩
  -- Step 1: compute the kinetic-energy increment from the velocity step.
  have hdiffV :
      dotProduct v₂ (Mv *ᵥ v₂) - dotProduct v₁ (Mv *ᵥ v₁) =
        dt * dotProduct (v₂ + v₁) (G *ᵥ p₁) := by
    have hid :
        dotProduct v₂ (Mv *ᵥ v₂) - dotProduct v₁ (Mv *ᵥ v₁) =
          dotProduct (v₂ + v₁) (Mv *ᵥ (v₂ - v₁)) := by
      rw [Matrix.mulVec_sub, dotProduct_sub, add_dotProduct, add_dotProduct,
        dotProduct_symm_mulVec hMv v₁ v₂]
      ring
    rw [hid, hv1, dotProduct_smul, smul_eq_mul]
  -- Step 2: compute the potential-energy increment from the two adjacent pressure steps.
  have hdiffP :
      dotProduct p₁ (Mp *ᵥ p₂) - dotProduct p₀ (Mp *ᵥ p₁) =
        dt * dotProduct p₁ (-(Gᵀ *ᵥ (v₂ + v₁)) + (s₁ + s₀)) := by
    have hid :
        dotProduct p₁ (Mp *ᵥ p₂) - dotProduct p₀ (Mp *ᵥ p₁) =
          dotProduct p₁ (Mp *ᵥ (p₂ - p₁) + Mp *ᵥ (p₁ - p₀)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_sub, dotProduct_add, dotProduct_sub, dotProduct_sub,
        dotProduct_symm_mulVec hMp p₁ p₀]
      ring
    rw [hid, hp1, hp0, ← smul_add, dotProduct_smul, smul_eq_mul]
    congr 2
    rw [Matrix.mulVec_add]
    ext j
    simp only [Pi.add_apply, Pi.neg_apply]
    ring
  -- Step 3: cancel the adjoint `G`-coupling terms in `2 * (E₂ - E₁)`.
  have hE :
      2 * (staggeredLeapfrogEnergy Mv Mp v₂ p₁ p₂ - staggeredLeapfrogEnergy Mv Mp v₁ p₀ p₁) =
        (dotProduct v₂ (Mv *ᵥ v₂) - dotProduct v₁ (Mv *ᵥ v₁)) +
          (dotProduct p₁ (Mp *ᵥ p₂) - dotProduct p₀ (Mp *ᵥ p₁)) := by
    simp only [staggeredLeapfrogEnergy_def]
    ring
  rw [hE, hdiffV, hdiffP, dotProduct_mulVec_eq_transpose G (v₂ + v₁) p₁,
    dotProduct_add, dotProduct_neg]
  ring

/-- Trajectory form of `PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_step_eq`. -/
theorem staggeredLeapfrogEnergy_step_eq_of_traj {Mv : Matrix ι₁ ι₁ ℝ} {Mp : Matrix ι₂ ι₂ ℝ}
    (hMv : Mv.IsSymm) (hMp : Mp.IsSymm) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ)
    {s : ℕ → ι₂ → ℝ} {v : ℕ → ι₁ → ℝ} {p : ℕ → ι₂ → ℝ}
    (htraj : IsStaggeredLeapfrogTrajectory Mv Mp G dt s v p) (n : ℕ) :
    2 * (staggeredLeapfrogEnergy Mv Mp (v (n + 2)) (p (n + 1)) (p (n + 2)) -
        staggeredLeapfrogEnergy Mv Mp (v (n + 1)) (p n) (p (n + 1))) =
      dt * dotProduct (p (n + 1)) (s (n + 1) + s n) :=
  staggeredLeapfrogEnergy_step_eq hMv hMp G dt (htraj n) (htraj (n + 1))

/-- Exact energy conservation for an unforced (`s = 0`) staggered leapfrog trajectory:
`staggeredLeapfrogEnergy Mv Mp (v (n + 1)) (p n) (p (n + 1))` is invariant across all `n : ℕ`. -/
theorem staggeredLeapfrogEnergy_conserved {Mv : Matrix ι₁ ι₁ ℝ} {Mp : Matrix ι₂ ι₂ ℝ}
    (hMv : Mv.IsSymm) (hMp : Mp.IsSymm) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ)
    {v : ℕ → ι₁ → ℝ} {p : ℕ → ι₂ → ℝ}
    (htraj : IsStaggeredLeapfrogTrajectory Mv Mp G dt (fun _ _ ↦ 0) v p) (n : ℕ) :
    staggeredLeapfrogEnergy Mv Mp (v (n + 1)) (p n) (p (n + 1)) =
      staggeredLeapfrogEnergy Mv Mp (v 1) (p 0) (p 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep := staggeredLeapfrogEnergy_step_eq_of_traj hMv hMp G dt htraj n
    have hzero : (fun _ : ι₂ ↦ (0 : ℝ)) + (fun _ : ι₂ ↦ (0 : ℝ)) = 0 := by ext; simp
    rw [hzero, dotProduct_zero, mul_zero] at hstep
    linarith

end Energy

/-! ### 3. Symmetric Midpoint Form and CFL Positive Definiteness -/

section MidpointAndCFL

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

private lemma dotProduct_symm_mulVec_polarization {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (pCur pNext : ι → ℝ) :
    dotProduct ((1 / 2 : ℝ) • (pCur + pNext)) (M *ᵥ ((1 / 2 : ℝ) • (pCur + pNext))) -
        (1 / 4 : ℝ) * dotProduct (pNext - pCur) (M *ᵥ (pNext - pCur)) =
      dotProduct pCur (M *ᵥ pNext) := by
  simp only [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub,
    smul_dotProduct, add_dotProduct, sub_dotProduct, dotProduct_smul, dotProduct_add,
    dotProduct_sub, smul_eq_mul, dotProduct_symm_mulVec hM pNext pCur]
  ring

private lemma dotProduct_mulVec_nonneg_of_posDef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) (x : ι → ℝ) : 0 ≤ dotProduct x (M *ᵥ x) := by
  simpa only [star_trivial] using hM.posSemidef.dotProduct_mulVec_nonneg x

private lemma dotProduct_mulVec_pos_of_posDef {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.PosDef) {x : ι → ℝ} (hx : x ≠ 0) : 0 < dotProduct x (M *ᵥ x) := by
  simpa only [star_trivial] using hM.dotProduct_mulVec_pos hx

/-- Symmetric midpoint quadratic-form identity for the staggered leapfrog energy:
whenever `Mp.IsSymm`, `MpInv * Mp = 1`, and the unforced pressure update
`Mp *ᵥ (pNext - pCur) = dt • (-(Gᵀ *ᵥ v))` holds, setting `pMid := (1 / 2 : ℝ) • (pCur + pNext)`
gives
`staggeredLeapfrogEnergy Mv Mp v pCur pNext =`
`  (1 / 2) * (v ⬝ᵥ ((Mv - (dt^2 / 4) • (G * MpInv * Gᵀ)) *ᵥ v) + pMid ⬝ᵥ (Mp *ᵥ pMid))`. -/
theorem staggeredLeapfrogEnergy_eq_midpoint_form [DecidableEq ι₂]
    {Mv : Matrix ι₁ ι₁ ℝ} {Mp MpInv : Matrix ι₂ ι₂ ℝ}
    (hMp : Mp.IsSymm) (hInv : MpInv * Mp = 1) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ)
    {v : ι₁ → ℝ} {pCur pNext : ι₂ → ℝ}
    (hpStep : Mp *ᵥ (pNext - pCur) = dt • (-(Gᵀ *ᵥ v))) :
    let pMid : ι₂ → ℝ := (1 / 2 : ℝ) • (pCur + pNext)
    staggeredLeapfrogEnergy Mv Mp v pCur pNext =
      (1 / 2 : ℝ) * (dotProduct v ((Mv - (dt ^ 2 / 4 : ℝ) • (G * MpInv * Gᵀ)) *ᵥ v) +
        dotProduct pMid (Mp *ᵥ pMid)) := by
  intro pMid
  -- Step 1: solve for `pNext - pCur` via `MpInv * Mp = 1`.
  have hdiff_eq : pNext - pCur = (-dt) • (MpInv *ᵥ (Gᵀ *ᵥ v)) := by
    calc pNext - pCur
        = (1 : Matrix ι₂ ι₂ ℝ) *ᵥ (pNext - pCur) := (Matrix.one_mulVec _).symm
      _ = (MpInv * Mp) *ᵥ (pNext - pCur) := by rw [hInv]
      _ = MpInv *ᵥ (Mp *ᵥ (pNext - pCur)) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = MpInv *ᵥ (dt • (-(Gᵀ *ᵥ v))) := by rw [hpStep]
      _ = (-dt) • (MpInv *ᵥ (Gᵀ *ᵥ v)) := by
          rw [Matrix.mulVec_smul, Matrix.mulVec_neg, smul_neg, neg_smul]
  -- Step 2: rewrite `(pNext - pCur) ⬝ᵥ Mp *ᵥ (pNext - pCur)` via `G * MpInv * Gᵀ`.
  have hpDiff_quad :
      dotProduct (pNext - pCur) (Mp *ᵥ (pNext - pCur)) =
        dt ^ 2 * dotProduct v ((G * MpInv * Gᵀ) *ᵥ v) := by
    have hcomm : Mp * MpInv = 1 := mul_eq_one_comm.mp hInv
    have hMpv : Mp *ᵥ (MpInv *ᵥ (Gᵀ *ᵥ v)) = Gᵀ *ᵥ v := by
      rw [Matrix.mulVec_mulVec, hcomm, Matrix.one_mulVec]
    have hGm : (G * MpInv * Gᵀ) *ᵥ v = G *ᵥ (MpInv *ᵥ (Gᵀ *ᵥ v)) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    calc dotProduct (pNext - pCur) (Mp *ᵥ (pNext - pCur))
        = dotProduct ((-dt) • (MpInv *ᵥ (Gᵀ *ᵥ v)))
            (Mp *ᵥ ((-dt) • (MpInv *ᵥ (Gᵀ *ᵥ v)))) := by rw [hdiff_eq]
      _ = (-dt) * ((-dt) *
            dotProduct (MpInv *ᵥ (Gᵀ *ᵥ v)) (Mp *ᵥ (MpInv *ᵥ (Gᵀ *ᵥ v)))) := by
          rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      _ = dt ^ 2 * dotProduct (MpInv *ᵥ (Gᵀ *ᵥ v)) (Gᵀ *ᵥ v) := by
          rw [hMpv]
          ring
      _ = dt ^ 2 * dotProduct v ((G * MpInv * Gᵀ) *ᵥ v) := by
          rw [← dotProduct_mulVec_eq_transpose G v (MpInv *ᵥ (Gᵀ *ᵥ v)), hGm]
  -- Step 3: combine polarization with the Schur-complement quadratic term.
  have hcur :
      dotProduct pCur (Mp *ᵥ pNext) =
        dotProduct pMid (Mp *ᵥ pMid) -
          (dt ^ 2 / 4 : ℝ) * dotProduct v ((G * MpInv * Gᵀ) *ᵥ v) := by
    rw [← dotProduct_symm_mulVec_polarization hMp pCur pNext, hpDiff_quad]
    ring
  rw [staggeredLeapfrogEnergy_def, hcur]
  simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  ring

/-- Trajectory specialization of
`PaperLib.NumericalAnalysis.staggeredLeapfrogEnergy_eq_midpoint_form` for an unforced (`s = 0`)
staggered leapfrog trajectory. -/
theorem staggeredLeapfrogEnergy_eq_midpoint_form_of_traj [DecidableEq ι₂]
    {Mv : Matrix ι₁ ι₁ ℝ} {Mp MpInv : Matrix ι₂ ι₂ ℝ}
    (hMp : Mp.IsSymm) (hInv : MpInv * Mp = 1) (G : Matrix ι₁ ι₂ ℝ) (dt : ℝ)
    {v : ℕ → ι₁ → ℝ} {p : ℕ → ι₂ → ℝ}
    (htraj : IsStaggeredLeapfrogTrajectory Mv Mp G dt (fun _ _ ↦ 0) v p) (n : ℕ) :
    let pMid : ι₂ → ℝ := (1 / 2 : ℝ) • (p n + p (n + 1))
    staggeredLeapfrogEnergy Mv Mp (v (n + 1)) (p n) (p (n + 1)) =
      (1 / 2 : ℝ) * (dotProduct (v (n + 1)) ((Mv - (dt ^ 2 / 4 : ℝ) • (G * MpInv * Gᵀ)) *ᵥ
          v (n + 1)) +
        dotProduct pMid (Mp *ᵥ pMid)) := by
  have hpStep : Mp *ᵥ (p (n + 1) - p n) = dt • (-(Gᵀ *ᵥ v (n + 1))) := by
    have hp := (htraj n).2
    have hzero : (fun _ : ι₂ ↦ (0 : ℝ)) = 0 := rfl
    simpa only [hzero, add_zero] using hp
  exact staggeredLeapfrogEnergy_eq_midpoint_form hMp hInv G dt hpStep

/-- Nonnegativity of `staggeredLeapfrogEnergy` under the CFL Schur-complement positive
definiteness hypothesis `(Mv - (dt^2 / 4) • (G * MpInv * Gᵀ)).PosDef` and `Mp.PosDef`. -/
theorem staggeredLeapfrogEnergy_nonneg_of_cfl [DecidableEq ι₂]
    {Mv : Matrix ι₁ ι₁ ℝ} {Mp MpInv : Matrix ι₂ ι₂ ℝ} {G : Matrix ι₁ ι₂ ℝ} {dt : ℝ}
    (hCFL : (Mv - (dt ^ 2 / 4 : ℝ) • (G * MpInv * Gᵀ)).PosDef)
    (hMp : Mp.PosDef) (hInv : MpInv * Mp = 1)
    {v : ι₁ → ℝ} {pCur pNext : ι₂ → ℝ}
    (hpStep : Mp *ᵥ (pNext - pCur) = dt • (-(Gᵀ *ᵥ v))) :
    0 ≤ staggeredLeapfrogEnergy Mv Mp v pCur pNext := by
  have hMpSymm : Mp.IsSymm := hMp.isHermitian
  rw [staggeredLeapfrogEnergy_eq_midpoint_form hMpSymm hInv G dt hpStep]
  have h1 := dotProduct_mulVec_nonneg_of_posDef hCFL v
  have h2 := dotProduct_mulVec_nonneg_of_posDef hMp ((1 / 2 : ℝ) • (pCur + pNext))
  positivity

/-- Strict positivity of `staggeredLeapfrogEnergy` for any nonzero state `(v, pMid)` under the
CFL Schur-complement condition `(Mv - (dt^2 / 4) • (G * MpInv * Gᵀ)).PosDef` and `Mp.PosDef`. -/
theorem staggeredLeapfrogEnergy_pos_of_cfl [DecidableEq ι₂]
    {Mv : Matrix ι₁ ι₁ ℝ} {Mp MpInv : Matrix ι₂ ι₂ ℝ} {G : Matrix ι₁ ι₂ ℝ} {dt : ℝ}
    (hCFL : (Mv - (dt ^ 2 / 4 : ℝ) • (G * MpInv * Gᵀ)).PosDef)
    (hMp : Mp.PosDef) (hInv : MpInv * Mp = 1)
    {v : ι₁ → ℝ} {pCur pNext : ι₂ → ℝ}
    (hpStep : Mp *ᵥ (pNext - pCur) = dt • (-(Gᵀ *ᵥ v)))
    (hne : v ≠ 0 ∨ (1 / 2 : ℝ) • (pCur + pNext) ≠ 0) :
    0 < staggeredLeapfrogEnergy Mv Mp v pCur pNext := by
  have hMpSymm : Mp.IsSymm := hMp.isHermitian
  rw [staggeredLeapfrogEnergy_eq_midpoint_form hMpSymm hInv G dt hpStep]
  have h1 := dotProduct_mulVec_nonneg_of_posDef hCFL v
  have h2 := dotProduct_mulVec_nonneg_of_posDef hMp ((1 / 2 : ℝ) • (pCur + pNext))
  rcases hne with hv | hp
  · have hv_pos := dotProduct_mulVec_pos_of_posDef hCFL hv
    linarith
  · have hp_pos := dotProduct_mulVec_pos_of_posDef hMp hp
    linarith

end MidpointAndCFL

/-! ### 4. In-Place Update Equivalence -/

section InPlaceEquivalence

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]

/-- Out-of-place temporary-RHS single step: computes `Rv := G *ᵥ pCur`, updates `vNext`, then
computes `Rp := -(Gᵀ *ᵥ vNext) + s`, and updates `pNext`. -/
@[expose]
noncomputable def staggeredLeapfrogRhsStep (ρ : ι₁ → ℝ) (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ι₂ → ℝ) (vPrev : ι₁ → ℝ) (pCur : ι₂ → ℝ) :
    (ι₁ → ℝ) × (ι₂ → ℝ) :=
  let Rv : ι₁ → ℝ := G *ᵥ pCur
  let vNext : ι₁ → ℝ := fun i ↦ vPrev i + dt * ((ρ i)⁻¹ * Rv i)
  let Rp : ι₂ → ℝ := -(Gᵀ *ᵥ vNext) + s
  let pNext : ι₂ → ℝ := fun j ↦ pCur j + dt * ((β j)⁻¹ * Rp j)
  (vNext, pNext)

/-- Definitional expansion of `PaperLib.NumericalAnalysis.staggeredLeapfrogRhsStep`. -/
theorem staggeredLeapfrogRhsStep_def (ρ : ι₁ → ℝ) (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ι₂ → ℝ) (vPrev : ι₁ → ℝ) (pCur : ι₂ → ℝ) :
    staggeredLeapfrogRhsStep ρ β G dt s vPrev pCur =
      (fun i ↦ vPrev i + dt * ((ρ i)⁻¹ * (G *ᵥ pCur) i),
        fun j ↦ pCur j + dt * ((β j)⁻¹ *
          (-(Gᵀ *ᵥ fun i ↦ vPrev i + dt * ((ρ i)⁻¹ * (G *ᵥ pCur) i)) j + s j))) := rfl

/-- Single-step in-place update equivalence: computing temporary right-hand-side arrays
`Rv, Rp` produces the exact same `(vNext, pNext)` pair as `staggeredLeapfrogStep` updating
`v` in place first and `p` second. -/
theorem staggeredLeapfrog_inPlace_eq_rhs (ρ : ι₁ → ℝ) (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ι₂ → ℝ) (vPrev : ι₁ → ℝ) (pCur : ι₂ → ℝ) :
    staggeredLeapfrogStep ρ β G dt s vPrev pCur =
      staggeredLeapfrogRhsStep ρ β G dt s vPrev pCur := by
  ext <;> rfl

/-- Trajectory formed by iterating `staggeredLeapfrogRhsStep`. -/
@[expose]
noncomputable def staggeredLeapfrogRhsTraj (ρ : ι₁ → ℝ) (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ℕ → ι₂ → ℝ) (v₀ : ι₁ → ℝ) (p₀ : ι₂ → ℝ) :
    ℕ → (ι₁ → ℝ) × (ι₂ → ℝ)
  | 0 => (v₀, p₀)
  | n + 1 =>
    let cur := staggeredLeapfrogRhsTraj ρ β G dt s v₀ p₀ n
    staggeredLeapfrogRhsStep ρ β G dt (s n) cur.1 cur.2

/-- Multi-step trajectory equivalence between in-place staggered updates (`staggeredLeapfrogTraj`)
and out-of-place temporary-RHS updates (`staggeredLeapfrogRhsTraj`). -/
theorem staggeredLeapfrog_inPlace_traj_eq (ρ : ι₁ → ℝ) (β : ι₂ → ℝ) (G : Matrix ι₁ ι₂ ℝ)
    (dt : ℝ) (s : ℕ → ι₂ → ℝ) (v₀ : ι₁ → ℝ) (p₀ : ι₂ → ℝ) (n : ℕ) :
    staggeredLeapfrogTraj ρ β G dt s v₀ p₀ n =
      staggeredLeapfrogRhsTraj ρ β G dt s v₀ p₀ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [staggeredLeapfrogTraj, staggeredLeapfrogRhsTraj, ih]
    exact staggeredLeapfrog_inPlace_eq_rhs ρ β G dt (s n) _ _

end InPlaceEquivalence

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private theorem staggeredLeapfrog_oscillator_conserved_and_cfl_witness (n : ℕ) :
    let ρ : Fin 1 → ℝ := fun _ ↦ 1
    let β : Fin 1 → ℝ := fun _ ↦ 1
    let G : Matrix (Fin 1) (Fin 1) ℝ := 1
    let s : ℕ → Fin 1 → ℝ := fun _ _ ↦ 0
    let v₀ : Fin 1 → ℝ := fun _ ↦ 0
    let p₀ : Fin 1 → ℝ := fun _ ↦ 1
    let traj := staggeredLeapfrogTraj ρ β G 1 s v₀ p₀
    IsStaggeredLeapfrogTrajectory (Matrix.diagonal ρ) (Matrix.diagonal β) G 1 s
        (fun k ↦ (traj k).1) (fun k ↦ (traj k).2) ∧
      staggeredLeapfrogEnergy (Matrix.diagonal ρ) (Matrix.diagonal β)
        (traj (n + 1)).1 (traj n).2 (traj (n + 1)).2 = (1 / 2 : ℝ) ∧
      (Matrix.diagonal ρ - ((1 : ℝ) ^ 2 / 4 : ℝ) •
        (G * Matrix.diagonal β * Gᵀ)).PosDef ∧
      ¬ (Matrix.diagonal ρ - ((3 : ℝ) ^ 2 / 4 : ℝ) •
        (G * Matrix.diagonal β * Gᵀ)).PosDef := by
  intro ρ β G s v₀ p₀ traj
  have hρ : ∀ i : Fin 1, ρ i ≠ 0 := fun _ ↦ one_ne_zero
  have hβ : ∀ j : Fin 1, β j ≠ 0 := fun _ ↦ one_ne_zero
  have htraj := isStaggeredLeapfrogTrajectory_staggeredLeapfrogTraj hρ hβ G 1 s v₀ p₀
  have hMv : (Matrix.diagonal ρ).IsSymm := Matrix.isSymm_diagonal ρ
  have hMp : (Matrix.diagonal β).IsSymm := Matrix.isSymm_diagonal β
  have hcons := staggeredLeapfrogEnergy_conserved hMv hMp G 1 htraj n
  have hE0 :
      staggeredLeapfrogEnergy (Matrix.diagonal ρ) (Matrix.diagonal β)
        (traj 1).1 (traj 0).2 (traj 1).2 = (1 / 2 : ℝ) := by
    have hv1 : (traj 1).1 0 = 1 := by
      simp [traj, staggeredLeapfrogTraj, staggeredLeapfrogStep, staggeredLeapfrogStepV, G, v₀, p₀,
        ρ]
    have hp1 : (traj 1).2 0 = 0 := by
      simp [traj, staggeredLeapfrogTraj, staggeredLeapfrogStep, staggeredLeapfrogStepP,
        staggeredLeapfrogStepV, G, v₀, p₀, ρ, β, s]
    have hp0 : (traj 0).2 0 = 1 := rfl
    rw [staggeredLeapfrogEnergy_def]
    simp only [dotProduct, Fin.sum_univ_one, Matrix.mulVec_diagonal, ρ, β, hv1, hp1, hp0]
    norm_num
  have hCFL_ok :
      (Matrix.diagonal ρ - ((1 : ℝ) ^ 2 / 4 : ℝ) • (G * Matrix.diagonal β * Gᵀ)).PosDef := by
    have hdiag :
        Matrix.diagonal ρ - ((1 : ℝ) ^ 2 / 4 : ℝ) • (G * Matrix.diagonal β * Gᵀ) =
          Matrix.diagonal (fun _ : Fin 1 ↦ (3 / 4 : ℝ)) := by
      ext i j
      fin_cases i; fin_cases j
      simp [ρ, β, G]
      norm_num
    rw [hdiag, Matrix.posDef_diagonal_iff]
    intro _
    norm_num
  have hCFL_bad :
      ¬ (Matrix.diagonal ρ - ((3 : ℝ) ^ 2 / 4 : ℝ) • (G * Matrix.diagonal β * Gᵀ)).PosDef := by
    intro hpd
    have hdiag := hpd.diag_pos (i := (0 : Fin 1))
    simp [ρ, β, G] at hdiag
    norm_num at hdiag
  exact ⟨htraj, hcons.trans hE0, hCFL_ok, hCFL_bad⟩

private theorem staggeredLeapfrog_twoByTwo_energy_and_cfl_witness (n : ℕ) :
    let ρ : Fin 2 → ℝ := fun _ ↦ 1
    let β : Fin 2 → ℝ := fun _ ↦ 1
    let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
    let s : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
    let v₀ : Fin 2 → ℝ := fun _ ↦ 0
    let p₀ : Fin 2 → ℝ := ![1, -1]
    let traj := staggeredLeapfrogTraj ρ β G (1 / 2) s v₀ p₀
    staggeredLeapfrogEnergy (Matrix.diagonal ρ) (Matrix.diagonal β)
        (traj (n + 1)).1 (traj n).2 (traj (n + 1)).2 = 1 ∧
      (Matrix.diagonal ρ - (((1 / 2 : ℝ) ^ 2 / 4 : ℝ)) •
        (G * Matrix.diagonal β * Gᵀ)).PosDef ∧
      ¬ (Matrix.diagonal ρ - (((2 : ℝ) ^ 2 / 4 : ℝ)) •
        (G * Matrix.diagonal β * Gᵀ)).PosDef := by
  intro ρ β G s v₀ p₀ traj
  have hρ : ∀ i : Fin 2, ρ i ≠ 0 := fun _ ↦ one_ne_zero
  have hβ : ∀ j : Fin 2, β j ≠ 0 := fun _ ↦ one_ne_zero
  have htraj := isStaggeredLeapfrogTrajectory_staggeredLeapfrogTraj hρ hβ G (1 / 2) s v₀ p₀
  have hMv : (Matrix.diagonal ρ).IsSymm := Matrix.isSymm_diagonal ρ
  have hMp : (Matrix.diagonal β).IsSymm := Matrix.isSymm_diagonal β
  have hcons := staggeredLeapfrogEnergy_conserved hMv hMp G (1 / 2) htraj n
  have hE0 :
      staggeredLeapfrogEnergy (Matrix.diagonal ρ) (Matrix.diagonal β)
        (traj 1).1 (traj 0).2 (traj 1).2 = 1 := by
    have hv10 : (traj 1).1 0 = 1 := by
      simp [traj, staggeredLeapfrogTraj, staggeredLeapfrogStep, staggeredLeapfrogStepV,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, G, v₀, p₀, ρ]
      norm_num
    have hv11 : (traj 1).1 1 = -1 := by
      simp [traj, staggeredLeapfrogTraj, staggeredLeapfrogStep, staggeredLeapfrogStepV,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, G, v₀, p₀, ρ]
      norm_num
    have hp10 : (traj 1).2 0 = 0 := by
      change (traj 0).2 0 + (1 / 2 : ℝ) * ((β 0)⁻¹ * (-(Gᵀ *ᵥ (traj 1).1) 0 + s 0 0)) = 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        hv10, hv11]
      have hp00' : (traj 0).2 0 = 1 := rfl
      have hG00 : G 0 0 = 1 := rfl
      have hG10 : G 1 0 = -1 := rfl
      rw [hp00', hG00, hG10]
      simp only [β, s, inv_one, one_mul, add_zero]
      norm_num
    have hp11 : (traj 1).2 1 = 0 := by
      change (traj 0).2 1 + (1 / 2 : ℝ) * ((β 1)⁻¹ * (-(Gᵀ *ᵥ (traj 1).1) 1 + s 0 1)) = 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
        hv10, hv11]
      have hp01' : (traj 0).2 1 = -1 := rfl
      have hG01 : G 0 1 = -1 := rfl
      have hG11 : G 1 1 = 1 := rfl
      rw [hp01', hG01, hG11]
      simp only [β, s, inv_one, one_mul, add_zero]
      norm_num
    have hp00 : (traj 0).2 0 = 1 := rfl
    have hp01 : (traj 0).2 1 = -1 := rfl
    rw [staggeredLeapfrogEnergy_def]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.mulVec_diagonal, ρ, β,
      hv10, hv11, hp10, hp11, hp00, hp01]
    norm_num
  have hdiag : Matrix.diagonal ρ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ρ]
  have hGGT : G * Gᵀ = (2 : ℝ) • G := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
      Matrix.transpose_apply, Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;>
    · dsimp [G]
      norm_num
  have hM1 :
      Matrix.diagonal ρ - (((1 / 2 : ℝ) ^ 2 / 4 : ℝ)) • (G * Matrix.diagonal β * Gᵀ) =
        1 - (((1 / 2 : ℝ) ^ 2 / 4 : ℝ)) • ((2 : ℝ) • G) := by
    change Matrix.diagonal ρ - (((1 / 2 : ℝ) ^ 2 / 4 : ℝ)) • (G * Matrix.diagonal ρ * Gᵀ) = _
    rw [hdiag, Matrix.mul_one, hGGT]
  have hM2 :
      Matrix.diagonal ρ - (((2 : ℝ) ^ 2 / 4 : ℝ)) • (G * Matrix.diagonal β * Gᵀ) =
        1 - (((2 : ℝ) ^ 2 / 4 : ℝ)) • ((2 : ℝ) • G) := by
    change Matrix.diagonal ρ - (((2 : ℝ) ^ 2 / 4 : ℝ)) • (G * Matrix.diagonal ρ * Gᵀ) = _
    rw [hdiag, Matrix.mul_one, hGGT]
  have hCFL_ok :
      (Matrix.diagonal ρ - (((1 / 2 : ℝ) ^ 2 / 4 : ℝ)) •
        (G * Matrix.diagonal β * Gᵀ)).PosDef := by
    rw [hM1, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [G]
    · simp only [star_trivial]
      have hquad :
          dotProduct x ((1 - (((1 / 2 : ℝ) ^ 2 / 4 : ℝ)) • ((2 : ℝ) • G)) *ᵥ x) =
            (3 / 4 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) + (1 / 8 : ℝ) * (x 0 + x 1) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, G, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        norm_num
        ring
      rw [hquad]
      have hx_ne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h0
        push Not at h0
        apply hx
        ext i
        fin_cases i
        · exact h0.1
        · exact h0.2
      rcases hx_ne with h0 | h1
      · have : 0 < x 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (x 1), sq_nonneg (x 0 + x 1)]
      · have : 0 < x 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 0 + x 1)]
  have hCFL_bad :
      ¬ (Matrix.diagonal ρ - (((2 : ℝ) ^ 2 / 4 : ℝ)) •
        (G * Matrix.diagonal β * Gᵀ)).PosDef := by
    intro hpd
    rw [hM2] at hpd
    have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ by
      have := congrFun h0 0
      simp [p₀] at this
    have hpos := hpd.dotProduct_mulVec_pos hp₀_ne
    have hneg :
        dotProduct p₀ ((1 - (((2 : ℝ) ^ 2 / 4 : ℝ)) • ((2 : ℝ) • G)) *ᵥ p₀) = -6 := by
      have hp0_0 : p₀ 0 = 1 := rfl
      have hp0_1 : p₀ 1 = -1 := rfl
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, G, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hp0_0, hp0_1]
      norm_num
    rw [star_trivial, hneg] at hpos
    linarith
  exact ⟨hcons.trans hE0, hCFL_ok, hCFL_bad⟩

end Witnesses

end PaperLib.NumericalAnalysis
