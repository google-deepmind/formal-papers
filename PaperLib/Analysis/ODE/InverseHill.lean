/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Symmetric Hill Propagators, Anti-Commutator Evolution, and Inverse Hill Potentials

This module develops the symmetric-interval propagator theory for one-dimensional Hill equations
`u''(t) + β(t) u(t) = 0`, its anti-commutator differential equation and Toeplitz symmetry for
even potentials, the explicit inverse Hill potential reconstruction formulas, and the differential
conservation law forcing `θ'(τ₀) = ±2` at zeros of the off-diagonal trajectory.

## Main declarations

* `ODE.symmetricHillPropagator`, `ODE.symmetricHillPropagatorAt`: symmetric-interval propagators
  `linearPropagator (Matrix.hillCompanionMatrix β) τ (-τ)` and
  `linearPropagator (Matrix.hillCompanionMatrix β) (t₀ + τ) (t₀ - τ)`, with `_def`, `_zero`,
  determinant, unit, shift, anti-commutator derivative
  (`ODE.hasDerivAt_symmetricHillPropagator`, `ODE.hasDerivAt_symmetricHillPropagator_antiComm`),
  companion anti-commutator identity (`ODE.hillCompanionMatrix_antiComm`), Toeplitz symmetry
  (`ODE.isToeplitz_symmetricHillPropagator`), and direct-to-inverse entry identities.
* `ODE.inverseHillPotential`, `ODE.regularizedInverseHillPotential`: singular and zero-regularized
  inverse Hill potentials recovering `β` from `θ(τ) = U(τ) 0 1`, with `_def` and `@[simp]`
  equations.
* `ODE.hasDerivAt_sq_mul_inverseHillPotential`, `ODE.mul_deriv_inverseHillPotential_add`,
  `ODE.deriv_eq_two_or_neg_two_of_tendsto_inverseHillPotential`,
  `ODE.deriv_eq_two_or_neg_two_of_tendsto_limit`: exact differential conservation law and
  necessary slope condition `θ'(τ₀) = ±2` at zeros.

## References

* Bogdan Mielnik, Jesús Fuentes, *Conceptual Problems in Quantum Squeezing*, arXiv:2406.06529
  (2024) (source licensed under CC BY 4.0).
-/

public section

open Set Filter TauCeti intervalIntegral
open scoped Matrix Matrix.Norms.Operator Topology ContDiff

namespace ODE

/-! ### Symmetric-Interval Hill Propagators -/

section SymmetricPropagatorDefs

/-- The **symmetric-interval Hill propagator** of a potential `β : ℝ → ℝ` over `[-τ, τ]`, defined
as `linearPropagator (Matrix.hillCompanionMatrix β) τ (-τ)`. -/
noncomputable def symmetricHillPropagator (β : ℝ → ℝ) (τ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  linearPropagator (Matrix.hillCompanionMatrix β) τ (-τ)

/-- Unfolded two-time propagator formula for `ODE.symmetricHillPropagator`. -/
theorem symmetricHillPropagator_def (β : ℝ → ℝ) (τ : ℝ) :
    symmetricHillPropagator β τ = linearPropagator (Matrix.hillCompanionMatrix β) τ (-τ) := by
  rfl

/-- At `τ = 0`, the symmetric-interval Hill propagator equals the identity matrix `1`. -/
@[simp, grind =] theorem symmetricHillPropagator_zero (β : ℝ → ℝ) :
    symmetricHillPropagator β 0 = 1 := by
  rw [symmetricHillPropagator_def, neg_zero, linearPropagator_def, dysonSeriesLeft_zero,
    dysonSeries_zero, mul_one]

/-- The **centered symmetric-interval Hill propagator** of `β : ℝ → ℝ` centered at `t₀` over
half-width `τ`, defined as `linearPropagator (Matrix.hillCompanionMatrix β) (t₀ + τ) (t₀ - τ)`. -/
noncomputable def symmetricHillPropagatorAt (β : ℝ → ℝ) (t₀ τ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  linearPropagator (Matrix.hillCompanionMatrix β) (t₀ + τ) (t₀ - τ)

/-- Unfolded two-time propagator formula for `ODE.symmetricHillPropagatorAt`. -/
theorem symmetricHillPropagatorAt_def (β : ℝ → ℝ) (t₀ τ : ℝ) :
    symmetricHillPropagatorAt β t₀ τ =
      linearPropagator (Matrix.hillCompanionMatrix β) (t₀ + τ) (t₀ - τ) := by rfl

/-- At half-width `τ = 0`, `ODE.symmetricHillPropagatorAt` evaluates to `1` for continuous `β`. -/
@[simp, grind =] theorem symmetricHillPropagatorAt_zero {β : ℝ → ℝ} (hβ : Continuous β)
    (t₀ : ℝ) : symmetricHillPropagatorAt β t₀ 0 = 1 := by
  rw [symmetricHillPropagatorAt_def, add_zero, sub_zero,
    linearPropagator_self (Matrix.continuous_hillCompanionMatrix hβ) t₀]

/-- Centering `ODE.symmetricHillPropagatorAt` at `t₀ = 0` recovers
`ODE.symmetricHillPropagator`. -/
@[simp, grind =] theorem symmetricHillPropagatorAt_zero_left (β : ℝ → ℝ) (τ : ℝ) :
    symmetricHillPropagatorAt β 0 τ = symmetricHillPropagator β τ := by
  rw [symmetricHillPropagatorAt_def, symmetricHillPropagator_def, zero_add, zero_sub]

end SymmetricPropagatorDefs

/-! ### Anti-Commutator Evolution, Toeplitz Symmetry, and Direct-to-Inverse Formulas -/

section AntiCommutatorAndToeplitz

private theorem hasDerivAt_entry {U : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {U' : Matrix (Fin 2) (Fin 2) ℝ} {τ : ℝ}
    (hU : HasDerivAt U U' τ) (i j : Fin 2) :
    HasDerivAt (fun s ↦ U s i j) (U' i j) τ := by
  let L : Matrix (Fin 2) (Fin 2) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun A ↦ by
        change ‖A i j‖ ≤ 1 * ‖A‖
        rw [one_mul]
        exact Matrix.norm_apply_le_linfty_opNorm A i j
  exact L.hasFDerivAt.comp_hasDerivAt τ hU

private theorem hasDerivAt_linearPropagator_comp {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] {p : ℝ → B} (hp : Continuous p) {f g : ℝ → ℝ} {f' g' τ : ℝ}
    (hf : HasDerivAt f f' τ) (hg : HasDerivAt g g' τ) :
    HasDerivAt (fun s ↦ linearPropagator p (f s) (g s))
      (f' • (p (f τ) * linearPropagator p (f τ) (g τ)) -
        g' • (linearPropagator p (f τ) (g τ) * p (g τ))) τ := by
  have hL := (hasDerivAt_dysonSeriesLeft hp (f τ)).scomp τ hf
  have hR := (hasDerivAt_dysonSeries hp.neg (g τ)).scomp τ hg
  simp_rw [linearPropagator_def]
  refine ((hL.mul hR).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  simp only [Pi.neg_apply, smul_mul_assoc, mul_smul_comm, mul_neg, mul_assoc]
  change f' • (p (f τ) * (dysonSeriesLeft p (f τ) * dysonSeries (-p) (g τ))) +
      g' • -(dysonSeriesLeft p (f τ) * (dysonSeries (-p) (g τ) * p (g τ))) =
    f' • (p (f τ) * (dysonSeriesLeft p (f τ) * dysonSeries (-p) (g τ))) -
      g' • (dysonSeriesLeft p (f τ) * (dysonSeries (-p) (g τ) * p (g τ)))
  rw [smul_neg, sub_eq_add_neg]

/-- For a continuous potential `β : ℝ → ℝ`, the centered symmetric-interval propagator
`ODE.symmetricHillPropagatorAt β t₀` coincides with `ODE.symmetricHillPropagator` of the
shifted potential `s ↦ β (t₀ + s)`. -/
theorem symmetricHillPropagatorAt_eq_shift {β : ℝ → ℝ} (hβ : Continuous β) (t₀ τ : ℝ) :
    symmetricHillPropagatorAt β t₀ τ = symmetricHillPropagator (fun s ↦ β (t₀ + s)) τ := by
  let A := Matrix.hillCompanionMatrix β
  let A₀ := Matrix.hillCompanionMatrix (fun s ↦ β (t₀ + s))
  have hA : Continuous A := Matrix.continuous_hillCompanionMatrix hβ
  have hA₀ : Continuous A₀ :=
    Matrix.continuous_hillCompanionMatrix (hβ.comp (continuous_const.add continuous_id))
  have hW : ∀ u : ℝ, HasDerivAt (fun r ↦ linearPropagator A (t₀ + r) (t₀ - τ))
      (A₀ u * linearPropagator A (t₀ + u) (t₀ - τ)) u := fun u ↦ by
    have hcomp := (hasDerivAt_linearPropagator_left hA (t₀ + u) (t₀ - τ)).scomp u
      ((hasDerivAt_id u).const_add t₀)
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    simp [A, A₀, Matrix.hillCompanionMatrix_def]
  have heq := eq_linearPropagator_mul hA₀ hW τ (-τ)
  have hself : linearPropagator A (t₀ + -τ) (t₀ - τ) = 1 := by
    rw [← sub_eq_add_neg, linearPropagator_self hA]
  simpa [symmetricHillPropagatorAt_def, symmetricHillPropagator_def, A, A₀, hself] using heq

/-- The determinant of `ODE.symmetricHillPropagator β τ` equals `1` for every continuous
potential `β : ℝ → ℝ`. -/
theorem det_symmetricHillPropagator {β : ℝ → ℝ} (hβ : Continuous β) (τ : ℝ) :
    (symmetricHillPropagator β τ).det = 1 := by
  rw [symmetricHillPropagator_def,
    det_linearPropagator_matrix (Matrix.continuous_hillCompanionMatrix hβ)]
  simp

/-- The determinant of `ODE.symmetricHillPropagatorAt β t₀ τ` equals `1` for every continuous
potential `β : ℝ → ℝ`. -/
theorem det_symmetricHillPropagatorAt {β : ℝ → ℝ} (hβ : Continuous β) (t₀ τ : ℝ) :
    (symmetricHillPropagatorAt β t₀ τ).det = 1 :=
  symmetricHillPropagatorAt_eq_shift hβ t₀ τ ▸
    det_symmetricHillPropagator (hβ.comp (continuous_const.add continuous_id)) τ

/-- Every value `ODE.symmetricHillPropagator β τ` of a continuous potential is a unit in
`Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isUnit_symmetricHillPropagator {β : ℝ → ℝ} (hβ : Continuous β) (τ : ℝ) :
    IsUnit (symmetricHillPropagator β τ) :=
  symmetricHillPropagator_def β τ ▸
    isUnit_linearPropagator (Matrix.continuous_hillCompanionMatrix hβ) τ (-τ)

/-- Every value `ODE.symmetricHillPropagatorAt β t₀ τ` of a continuous potential is a unit in
`Matrix (Fin 2) (Fin 2) ℝ`. -/
theorem isUnit_symmetricHillPropagatorAt {β : ℝ → ℝ} (hβ : Continuous β) (t₀ τ : ℝ) :
    IsUnit (symmetricHillPropagatorAt β t₀ τ) :=
  symmetricHillPropagatorAt_def β t₀ τ ▸
    isUnit_linearPropagator (Matrix.continuous_hillCompanionMatrix hβ) (t₀ + τ) (t₀ - τ)

/-- General two-sided differential equation satisfied by `ODE.symmetricHillPropagator β` for
any continuous potential `β : ℝ → ℝ`. -/
theorem hasDerivAt_symmetricHillPropagator {β : ℝ → ℝ} (hβ : Continuous β) (τ : ℝ) :
    HasDerivAt (symmetricHillPropagator β)
      (Matrix.hillCompanionMatrix β τ * symmetricHillPropagator β τ +
        symmetricHillPropagator β τ * Matrix.hillCompanionMatrix β (-τ)) τ := by
  refine (hasDerivAt_linearPropagator_comp (Matrix.continuous_hillCompanionMatrix hβ)
    (hasDerivAt_id τ) (hasDerivAt_id τ).neg).congr_deriv ?_
  simp only [id_eq, Pi.neg_apply, one_smul, neg_smul, sub_neg_eq_add, symmetricHillPropagator_def]

/-- **Anti-commutator evolution for even potentials.** If `β : ℝ → ℝ` is continuous and even
(`∀ τ, β (-τ) = β τ`), then `U = symmetricHillPropagator β` solves
`U'(τ) = Λ(τ) U(τ) + U(τ) Λ(τ)` everywhere on `ℝ`, where `Λ = Matrix.hillCompanionMatrix β`. -/
theorem hasDerivAt_symmetricHillPropagator_antiComm {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    HasDerivAt (symmetricHillPropagator β)
      (Matrix.hillCompanionMatrix β τ * symmetricHillPropagator β τ +
        symmetricHillPropagator β τ * Matrix.hillCompanionMatrix β τ) τ := by
  refine (hasDerivAt_symmetricHillPropagator hβ τ).congr_deriv ?_
  rw [show Matrix.hillCompanionMatrix β (-τ) = Matrix.hillCompanionMatrix β τ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [heven τ]]

/-- **Centered anti-commutator evolution.** If `β : ℝ → ℝ` is continuous and symmetric about `t₀`
(`∀ τ, β (t₀ - τ) = β (t₀ + τ)`), then `U = symmetricHillPropagatorAt β t₀` solves
`U'(τ) = Λ(t₀ + τ) U(τ) + U(τ) Λ(t₀ + τ)` everywhere on `ℝ`. -/
theorem hasDerivAt_symmetricHillPropagatorAt_antiComm {β : ℝ → ℝ} (hβ : Continuous β) {t₀ : ℝ}
    (hsymm : ∀ τ, β (t₀ - τ) = β (t₀ + τ)) (τ : ℝ) :
    HasDerivAt (symmetricHillPropagatorAt β t₀)
      (Matrix.hillCompanionMatrix β (t₀ + τ) * symmetricHillPropagatorAt β t₀ τ +
        symmetricHillPropagatorAt β t₀ τ * Matrix.hillCompanionMatrix β (t₀ + τ)) τ := by
  have hd := hasDerivAt_linearPropagator_comp (Matrix.continuous_hillCompanionMatrix hβ)
    ((hasDerivAt_id τ).const_add t₀) ((hasDerivAt_id τ).const_sub t₀)
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
  have hmat :
      Matrix.hillCompanionMatrix β (t₀ - τ) = Matrix.hillCompanionMatrix β (t₀ + τ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hsymm τ]
  simp only [id_eq, one_smul, neg_smul, sub_neg_eq_add, symmetricHillPropagatorAt_def, hmat]

/-- Entrywise expansion of the anti-commutator `Λ * U + U * Λ` for a Hill companion matrix
`Λ = Matrix.hillCompanionMatrix β t`. -/
theorem hillCompanionMatrix_antiComm_apply (β : ℝ → ℝ) (t : ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ)
    (i j : Fin 2) :
    (Matrix.hillCompanionMatrix β t * U + U * Matrix.hillCompanionMatrix β t) i j =
      ((U 1 0 - β t * U 0 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        U.trace • Matrix.hillCompanionMatrix β t) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two] <;> ring

/-- **Hill companion anti-commutator decomposition.** For any `β : ℝ → ℝ`, `t : ℝ`, and
`U : Matrix (Fin 2) (Fin 2) ℝ`, writing `Λ = Matrix.hillCompanionMatrix β t`,
`Λ * U + U * Λ = (U 1 0 - β t * U 0 1) • 1 + U.trace • Λ`. -/
theorem hillCompanionMatrix_antiComm (β : ℝ → ℝ) (t : ℝ) (U : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix.hillCompanionMatrix β t * U + U * Matrix.hillCompanionMatrix β t =
      (U 1 0 - β t * U 0 1) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        U.trace • Matrix.hillCompanionMatrix β t :=
  Matrix.ext fun i j ↦ hillCompanionMatrix_antiComm_apply β t U i j

/-- For a continuous even potential `β : ℝ → ℝ`, the diagonal entries of
`ODE.symmetricHillPropagator β τ` are equal at every `τ : ℝ`. -/
theorem symmetricHillPropagator_zero_zero_eq_one_one {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    (symmetricHillPropagator β τ) 0 0 = (symmetricHillPropagator β τ) 1 1 := by
  let f : ℝ → ℝ :=
    fun s ↦ (symmetricHillPropagator β s) 0 0 - (symmetricHillPropagator β s) 1 1
  have hf : ∀ s, HasDerivAt f 0 s := fun s ↦ by
    have hs := hasDerivAt_symmetricHillPropagator_antiComm hβ heven s
    have h0 := hasDerivAt_entry hs 0 0
    have h1 := hasDerivAt_entry hs 1 1
    exact (h0.sub h1).congr_deriv (by
      rw [hillCompanionMatrix_antiComm_apply, hillCompanionMatrix_antiComm_apply]
      simp)
  exact sub_eq_zero.1 ((is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt)
    (fun s ↦ (hf s).deriv) τ 0).trans (by simp [f]))

/-- **Toeplitz symmetry of symmetric Hill propagators.** For every continuous even potential
`β : ℝ → ℝ` and every `τ : ℝ`, `ODE.symmetricHillPropagator β τ` is a `2 × 2` Toeplitz
matrix. -/
theorem isToeplitz_symmetricHillPropagator {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    (symmetricHillPropagator β τ).IsToeplitz := by
  intro i j i' j' hij; have hdiag := symmetricHillPropagator_zero_zero_eq_one_one hβ heven τ
  fin_cases i <;> fin_cases j <;> fin_cases i' <;> fin_cases j' <;> simp_all

/-- Each diagonal entry of `ODE.symmetricHillPropagator β τ` (for continuous even `β`) equals
`(1 / 2 : ℝ) * (symmetricHillPropagator β τ).trace`. -/
theorem symmetricHillPropagator_zero_zero_eq_half_trace {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    (symmetricHillPropagator β τ) 0 0 = (1 / 2 : ℝ) * (symmetricHillPropagator β τ).trace := by
  rw [Matrix.trace_fin_two, ← symmetricHillPropagator_zero_zero_eq_one_one hβ heven τ]; ring

/-- **Off-diagonal derivative identity.** For continuous even `β : ℝ → ℝ`, the `(0, 1)` entry
`θ τ = (symmetricHillPropagator β τ) 0 1` has derivative `(symmetricHillPropagator β τ).trace` at
every `τ : ℝ`. -/
theorem hasDerivAt_symmetricHillPropagator_zero_one {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    HasDerivAt (fun s ↦ (symmetricHillPropagator β s) 0 1)
      (symmetricHillPropagator β τ).trace τ := by
  refine (hasDerivAt_entry (hasDerivAt_symmetricHillPropagator_antiComm hβ heven τ) 0 1).congr_deriv
    ?_
  rw [hillCompanionMatrix_antiComm_apply]
  simp

/-- Each diagonal entry `(symmetricHillPropagator β τ) 0 0` (and `1 1`) equals half the first
derivative `deriv (fun s ↦ (symmetricHillPropagator β s) 0 1) τ / 2`. -/
theorem symmetricHillPropagator_zero_zero_eq_deriv {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    (symmetricHillPropagator β τ) 0 0 =
      deriv (fun s ↦ (symmetricHillPropagator β s) 0 1) τ / 2 := by
  rw [(hasDerivAt_symmetricHillPropagator_zero_one hβ heven τ).deriv,
    symmetricHillPropagator_zero_zero_eq_half_trace hβ heven τ, one_div, mul_comm, div_eq_mul_inv]

/-- Whenever `θ τ = (symmetricHillPropagator β τ) 0 1 ≠ 0` (with `β` continuous and even), the
`(1, 0)` entry is determined algebraically by `((deriv θ τ / 2) ^ 2 - 1) / θ τ`. -/
theorem symmetricHillPropagator_one_zero_eq {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) {τ : ℝ} (hθ : (symmetricHillPropagator β τ) 0 1 ≠ 0) :
    (symmetricHillPropagator β τ) 1 0 =
      ((deriv (fun s ↦ (symmetricHillPropagator β s) 0 1) τ / 2) ^ 2 - 1) /
        (symmetricHillPropagator β τ) 0 1 := by
  have hdet := det_symmetricHillPropagator hβ τ; rw [Matrix.det_fin_two] at hdet
  have h00 := symmetricHillPropagator_zero_zero_eq_deriv hβ heven τ
  have h11 := (symmetricHillPropagator_zero_zero_eq_one_one hβ heven τ).symm.trans h00
  rw [h00, h11] at hdet; field_simp; linarith

/-- Second derivative identity for `θ s = (symmetricHillPropagator β s) 0 1` when `β` is
continuous and even: `iteratedDeriv 2 θ τ = 2 * (U τ 1 0 - β τ * θ τ)`. -/
theorem iteratedDeriv_two_symmetricHillPropagator_zero_one {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) (τ : ℝ) :
    iteratedDeriv 2 (fun s ↦ (symmetricHillPropagator β s) 0 1) τ =
      2 * ((symmetricHillPropagator β τ) 1 0 - β τ * (symmetricHillPropagator β τ) 0 1) := by
  have hderiv_eq : deriv (fun s ↦ (symmetricHillPropagator β s) 0 1) =
      fun s ↦ (symmetricHillPropagator β s).trace :=
    funext fun s ↦ (hasDerivAt_symmetricHillPropagator_zero_one hβ heven s).deriv
  have htr : HasDerivAt (fun s ↦ (symmetricHillPropagator β s).trace)
      (2 * ((symmetricHillPropagator β τ) 1 0 - β τ * (symmetricHillPropagator β τ) 0 1)) τ := by
    have hs := hasDerivAt_symmetricHillPropagator_antiComm hβ heven τ
    refine ((hasDerivAt_entry hs 0 0).add (hasDerivAt_entry hs 1 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ by simp [Matrix.trace_fin_two]) |>.congr_deriv ?_
    rw [hillCompanionMatrix_antiComm_apply, hillCompanionMatrix_antiComm_apply]
    simp; ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv_eq, htr.deriv]

end AntiCommutatorAndToeplitz

/-! ### Inverse Hill Potential and Differential Conservation Law -/

section InverseHillDefinitions

/-- The **inverse Hill potential** associated with an off-diagonal trajectory `θ : ℝ → ℝ`, given
for `θ τ ≠ 0` by `-(iteratedDeriv 2 θ τ) / (2 * θ τ) + ((deriv θ τ / 2) ^ 2 - 1) / (θ τ) ^ 2`. -/
noncomputable def inverseHillPotential (θ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  -(iteratedDeriv 2 θ τ) / (2 * θ τ) + ((deriv θ τ / 2) ^ 2 - 1) / (θ τ) ^ 2

/-- Unfolded formula for `ODE.inverseHillPotential`. -/
theorem inverseHillPotential_def (θ : ℝ → ℝ) (τ : ℝ) :
    inverseHillPotential θ τ =
      -(iteratedDeriv 2 θ τ) / (2 * θ τ) + ((deriv θ τ / 2) ^ 2 - 1) / (θ τ) ^ 2 := by rfl

/-- The **regularized inverse Hill potential** associated with `θ : ℝ → ℝ`, extending
`ODE.inverseHillPotential θ` across simple zeros `θ τ = 0` by
`-(iteratedDeriv 3 θ τ) / (4 * deriv θ τ)`. -/
noncomputable def regularizedInverseHillPotential (θ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  if θ τ = 0 then -(iteratedDeriv 3 θ τ) / (4 * deriv θ τ) else inverseHillPotential θ τ

/-- Unfolded conditional formula for `ODE.regularizedInverseHillPotential`. -/
theorem regularizedInverseHillPotential_def (θ : ℝ → ℝ) (τ : ℝ) :
    regularizedInverseHillPotential θ τ =
      if θ τ = 0 then -(iteratedDeriv 3 θ τ) / (4 * deriv θ τ) else inverseHillPotential θ τ := by
  rfl

/-- At a zero `θ τ = 0`, `ODE.regularizedInverseHillPotential θ τ` takes the removable-limit
value `-(iteratedDeriv 3 θ τ) / (4 * deriv θ τ)`. -/
@[simp] theorem regularizedInverseHillPotential_of_eq_zero {θ : ℝ → ℝ} {τ : ℝ} (h : θ τ = 0) :
    regularizedInverseHillPotential θ τ = -(iteratedDeriv 3 θ τ) / (4 * deriv θ τ) := by
  rw [regularizedInverseHillPotential_def, ite_eq_left_iff]; exact fun hne ↦ absurd h hne

/-- Away from zeros (`θ τ ≠ 0`), `ODE.regularizedInverseHillPotential θ τ` coincides with
`ODE.inverseHillPotential θ τ`. -/
@[simp] theorem regularizedInverseHillPotential_of_ne_zero {θ : ℝ → ℝ} {τ : ℝ} (h : θ τ ≠ 0) :
    regularizedInverseHillPotential θ τ = inverseHillPotential θ τ := by
  rw [regularizedInverseHillPotential_def, ite_eq_right_iff]; exact fun h0 ↦ absurd h0 h

/-- **Direct-to-inverse potential formula.** For any continuous even potential `β : ℝ → ℝ`,
setting `θ s = (symmetricHillPropagator β s) 0 1`, whenever `θ τ ≠ 0` we have
`β τ = -(iteratedDeriv 2 θ τ) / (2 * θ τ) + ((deriv θ τ / 2) ^ 2 - 1) / (θ τ) ^ 2`. -/
theorem potential_eq_of_symmetricHillPropagator {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) {τ : ℝ} (hθ : (symmetricHillPropagator β τ) 0 1 ≠ 0) :
    let θ := fun s ↦ (symmetricHillPropagator β s) 0 1
    β τ = -(iteratedDeriv 2 θ τ) / (2 * θ τ) + ((deriv θ τ / 2) ^ 2 - 1) / (θ τ) ^ 2 := by
  intro θ
  have h10 := symmetricHillPropagator_one_zero_eq hβ heven hθ
  have h2 := iteratedDeriv_two_symmetricHillPropagator_zero_one hβ heven τ
  dsimp only [θ]; rw [h2, h10]; field_simp; ring

/-- Identification of `β τ` with `ODE.inverseHillPotential θ τ` away from zeros of
`θ s = (symmetricHillPropagator β s) 0 1` for continuous even `β`. -/
theorem eq_inverseHillPotential_of_symmetricHillPropagator {β : ℝ → ℝ} (hβ : Continuous β)
    (heven : ∀ τ, β (-τ) = β τ) {τ : ℝ} (hθ : (symmetricHillPropagator β τ) 0 1 ≠ 0) :
    β τ = inverseHillPotential (fun s ↦ (symmetricHillPropagator β s) 0 1) τ :=
  potential_eq_of_symmetricHillPropagator hβ heven hθ

end InverseHillDefinitions

section ConservationAndSlope

private theorem contDiffAt_deriv_of_succ {m : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ (m + 1) f x₀) : ContDiffAt ℝ m (deriv f) x₀ := by
  rw [show deriv f = fun x ↦ fderiv ℝ f x 1 from by ext x; simp]
  exact (hf.fderiv_right (le_refl _)).clm_apply contDiffAt_const

private theorem contDiffAt_iteratedDeriv (n : ℕ) {k m : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ n f x₀) (hkm : k + m ≤ n) :
    ContDiffAt ℝ m (iteratedDeriv k f) x₀ := by
  induction k generalizing m with
  | zero =>
    rw [iteratedDeriv_zero]
    exact hf.of_le (by exact_mod_cast Nat.le_trans (Nat.le_add_left m 0) hkm)
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact contDiffAt_deriv_of_succ (ih (m := m + 1) (by omega))

private theorem hasDerivAt_iteratedDeriv_of_lt (n : ℕ) {k : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ n f x₀) (hkn : k < n) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f x₀) x₀ := by
  rw [iteratedDeriv_succ]
  exact (contDiffAt_iteratedDeriv n hf (m := 1) (by omega)).differentiableAt_one.hasDerivAt

private theorem continuousAt_iteratedDeriv_of_le (n : ℕ) {k : ℕ} {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContDiffAt ℝ n f x₀) (hkn : k ≤ n) : ContinuousAt (iteratedDeriv k f) x₀ :=
  (contDiffAt_iteratedDeriv n hf (m := 0) (by omega)).continuousAt

private theorem sq_mul_inverseHillPotential_eq_of_ne {θ : ℝ → ℝ} {t : ℝ} (ht : θ t ≠ 0) :
    θ t ^ 2 * inverseHillPotential θ t =
      -(1 / 2 : ℝ) * θ t * iteratedDeriv 2 θ t + (deriv θ t / 2) ^ 2 - 1 := by
  rw [inverseHillPotential_def]; field_simp; ring

/-- **Exact differential conservation law.** If `θ` is `C³` at `τ` and `θ τ ≠ 0`, then
`t ↦ θ t ^ 2 * inverseHillPotential θ t` is differentiable at `τ` with derivative
`-(1 / 2 : ℝ) * θ τ * iteratedDeriv 3 θ τ`. -/
theorem hasDerivAt_sq_mul_inverseHillPotential {θ : ℝ → ℝ} {τ : ℝ} (hθ : ContDiffAt ℝ 3 θ τ)
    (hne : θ τ ≠ 0) :
    HasDerivAt (fun t ↦ θ t ^ 2 * inverseHillPotential θ t)
      (-(1 / 2 : ℝ) * θ τ * iteratedDeriv 3 θ τ) τ := by
  have h0 : HasDerivAt θ (deriv θ τ) τ := by
    simpa using hasDerivAt_iteratedDeriv_of_lt 3 hθ (k := 0) (by omega)
  have h1 : HasDerivAt (deriv θ) (iteratedDeriv 2 θ τ) τ := by
    simpa using hasDerivAt_iteratedDeriv_of_lt 3 hθ (k := 1) (by omega)
  have h2 : HasDerivAt (iteratedDeriv 2 θ) (iteratedDeriv 3 θ τ) τ :=
    hasDerivAt_iteratedDeriv_of_lt 3 hθ (k := 2) (by omega)
  have hF : HasDerivAt
      (fun t ↦ (-(1 / 2 : ℝ) * θ t) * iteratedDeriv 2 θ t + (deriv θ t / 2) ^ 2 - 1)
      (-(1 / 2 : ℝ) * θ τ * iteratedDeriv 3 θ τ) τ := by
    refine (((h0.const_mul (-(1 / 2 : ℝ))).mul h2).add ((h1.div_const 2).pow 2) |>.sub_const
      1).congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring
  exact hF.congr_of_eventuallyEq
    ((hθ.continuousAt.eventually_ne hne).mono fun t ht ↦
      sq_mul_inverseHillPotential_eq_of_ne ht)

/-- **Differential conservation identity for the inverse potential.** Under `ContDiffAt ℝ 3 θ τ`
and `θ τ ≠ 0`, `θ τ * deriv (inverseHillPotential θ) τ + 2 * deriv θ τ * inverseHillPotential θ τ
= -(1 / 2 : ℝ) * iteratedDeriv 3 θ τ`. -/
theorem mul_deriv_inverseHillPotential_add {θ : ℝ → ℝ} {τ : ℝ} (hθ : ContDiffAt ℝ 3 θ τ)
    (hne : θ τ ≠ 0) :
    θ τ * deriv (inverseHillPotential θ) τ + 2 * deriv θ τ * inverseHillPotential θ τ =
      -(1 / 2 : ℝ) * iteratedDeriv 3 θ τ := by
  have h0 : HasDerivAt θ (deriv θ τ) τ := by
    simpa using hasDerivAt_iteratedDeriv_of_lt 3 hθ (k := 0) (by omega)
  have hsq := hasDerivAt_sq_mul_inverseHillPotential hθ hne
  have hq_diff : DifferentiableAt ℝ (inverseHillPotential θ) τ :=
    (hsq.differentiableAt.div (h0.differentiableAt.pow 2)
      (pow_ne_zero 2 hne)).congr_of_eventuallyEq
      ((hθ.continuousAt.eventually_ne hne).mono fun t ht ↦
        (mul_div_cancel_left₀ _ (pow_ne_zero 2 ht)).symm)
  have heq := ((h0.pow 2).mul hq_diff.hasDerivAt).unique hsq
  simp only [Pi.pow_apply] at heq
  apply mul_left_cancel₀ hne; linear_combination heq

/-- **Necessary slope condition `θ'(τ₀) = ±2` at zeros.** If `θ` is `C²` at `τ₀`, `θ τ₀ = 0`,
`θ` does not vanish identically in any punctured neighborhood of `τ₀`, and
`θ t ^ 2 * inverseHillPotential θ t → 0` as `t → τ₀` (`t ≠ τ₀`), then
`deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2`. -/
theorem deriv_eq_two_or_neg_two_of_tendsto_inverseHillPotential {θ : ℝ → ℝ} {τ₀ : ℝ}
    (hθ : ContDiffAt ℝ 2 θ τ₀) (h0 : θ τ₀ = 0) (hne : ∃ᶠ t in 𝓝[≠] τ₀, θ t ≠ 0)
    (htend : Tendsto (fun t ↦ θ t ^ 2 * inverseHillPotential θ t) (𝓝[≠] τ₀) (𝓝 0)) :
    deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2 := by
  let G : ℝ → ℝ := fun t ↦ -(1 / 2 : ℝ) * θ t * iteratedDeriv 2 θ t + (deriv θ t / 2) ^ 2 - 1
  have hc0 := hθ.continuousAt
  have hc1 : ContinuousAt (deriv θ) τ₀ := by
    simpa using continuousAt_iteratedDeriv_of_le 2 hθ (k := 1) (by omega)
  have hc2 := continuousAt_iteratedDeriv_of_le 2 hθ (k := 2) (by omega)
  have hG : ContinuousAt G τ₀ :=
    (((continuousAt_const.mul hc0).mul hc2).add ((hc1.div_const 2).pow 2)).sub_const 1
  let F : Filter ℝ := 𝓝[≠] τ₀ ⊓ principal {t | θ t ≠ 0}
  have hF_ne : F.NeBot := frequently_iff_neBot.1 hne
  have hev_F : (fun t ↦ θ t ^ 2 * inverseHillPotential θ t) =ᶠ[F] G := by
    rw [EventuallyEq, eventually_inf_principal]
    exact Eventually.of_forall fun _ ht ↦ sq_mul_inverseHillPotential_eq_of_ne ht
  have h1 : Tendsto G F (𝓝 0) := (htend.mono_left inf_le_left).congr' hev_F
  have h2 : Tendsto G F (𝓝 (G τ₀)) := hG.continuousWithinAt.tendsto.mono_left inf_le_left
  have hG0 : G τ₀ = 0 := (tendsto_nhds_unique h1 h2).symm
  have hsq : (deriv θ τ₀ / 2) ^ 2 = 1 := by dsimp only [G] at hG0; rw [h0] at hG0; linarith
  rcases sq_eq_one_iff.1 hsq with hpos | hneg
  · left; linarith
  · right; linarith

/-- Specialization of `ODE.deriv_eq_two_or_neg_two_of_tendsto_inverseHillPotential` when
`inverseHillPotential θ t` converges to a finite limit `L` along `𝓝[≠] τ₀`. -/
theorem deriv_eq_two_or_neg_two_of_tendsto_limit {θ : ℝ → ℝ} {τ₀ L : ℝ}
    (hθ : ContDiffAt ℝ 2 θ τ₀) (h0 : θ τ₀ = 0) (hne : ∃ᶠ t in 𝓝[≠] τ₀, θ t ≠ 0)
    (htend : Tendsto (inverseHillPotential θ) (𝓝[≠] τ₀) (𝓝 L)) :
    deriv θ τ₀ = 2 ∨ deriv θ τ₀ = -2 := by
  have hθ0 : Tendsto θ (𝓝[≠] τ₀) (𝓝 0) := by
    simpa [h0] using hθ.continuousAt.continuousWithinAt.tendsto
  exact deriv_eq_two_or_neg_two_of_tendsto_inverseHillPotential hθ h0 hne
    (by simpa using (hθ0.pow 2).mul htend)

end ConservationAndSlope

end ODE

end
