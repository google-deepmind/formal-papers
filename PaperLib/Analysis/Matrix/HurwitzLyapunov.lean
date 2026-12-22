/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ODE.Observability
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import PaperLib.Analysis.ODE.RouthHurwitz
import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Data.Matrix.DotProduct
import TauCeti.Probability.Distributions.Gaussian.Continuity

/-!
# Hurwitz Controllability Gramians, Continuous Lyapunov Integrals, and Gaussian Limits

This module develops continuous-time finite- and infinite-horizon controllability Gramians,
differential and algebraic continuous Lyapunov equations for Hurwitz-stable matrices, Kalman
controllability equivalences for positive definiteness, Ornstein–Uhlenbeck transient covariance
convergence, and weak convergence of Gaussian laws on arbitrary finite index types over `ℝ`.

## Main declarations

- `Matrix.continuousControllabilityGramian`, `Matrix.infiniteControllabilityGramian`,
  `Matrix.ouCovariance`: finite-horizon and infinite-horizon continuous controllability Gramians and
  Ornstein–Uhlenbeck transient covariance matrices.
- `Matrix.continuousControllabilityGramian_apply`, `Matrix.ouCovariance_apply`,
  `Matrix.continuousControllabilityGramian_add`,
  `Matrix.isSymm_continuousControllabilityGramian`,
  `Matrix.dotProduct_continuousControllabilityGramian_mulVec`,
  `Matrix.posSemidef_continuousControllabilityGramian`,
  `Matrix.posSemidef_continuousControllabilityGramian_sub_of_le`,
  `Matrix.hasDerivAt_exp_smul_mul_exp_smul_transpose`,
  `Matrix.hasDerivAt_continuousControllabilityGramian`,
  `Matrix.mul_continuousControllabilityGramian_add_mul_transpose`.
- `Matrix.IsHurwitzStable.transpose`,
  `Matrix.IsHurwitzStable.exists_l2_opNorm_exp_smul_le`,
  `Matrix.IsHurwitzStable.tendsto_exp_smul_atTop_zero`,
  `Matrix.IsHurwitzStable.integrableOn_exp_smul_mul_exp_smul_transpose`,
  `Matrix.IsHurwitzStable.tendsto_continuousControllabilityGramian`,
  `Matrix.IsHurwitzStable.infiniteControllabilityGramian_apply`,
  `Matrix.isSymm_infiniteControllabilityGramian`,
  `Matrix.posSemidef_infiniteControllabilityGramian`,
  `Matrix.IsHurwitzStable.mul_infiniteControllabilityGramian_add_mul_transpose`,
  `Matrix.IsHurwitzStable.eq_zero_of_mul_add_mul_transpose_eq_zero`,
  `Matrix.IsHurwitzStable.existsUnique_mul_add_mul_transpose_eq_neg_mul_transpose`.
- `Matrix.posDef_continuousControllabilityGramian_iff`,
  `Matrix.IsControllable.posDef_continuousControllabilityGramian`,
  `Matrix.posDef_continuousControllabilityGramian_of_controllabilityRank_eq_card`,
  `Matrix.IsHurwitzStable.posDef_infiniteControllabilityGramian_iff`,
  `Matrix.IsHurwitzStable.posDef_infiniteControllabilityGramian`,
  `Matrix.IsHurwitzStable.posDef_infiniteControllabilityGramian_of_rank_eq`.
- `Matrix.isSymm_ouCovariance`, `Matrix.posSemidef_ouCovariance`,
  `Matrix.IsHurwitzStable.tendsto_ouCovariance`,
  `Matrix.IsHurwitzStable.tendsto_multivariateGaussian_ouCovariance`.
- Concrete `Fin 2` witnesses: `Matrix.hurwitzControllableAFinTwo`,
  `Matrix.hurwitzUncontrollableAFinTwo`, `Matrix.hurwitzWitnessBFinTwo`,
  `Matrix.infiniteControllabilityGramian_hurwitzControllable_eq`,
  `Matrix.posDef_infiniteControllabilityGramian_hurwitzControllable`,
  `Matrix.infiniteControllabilityGramian_hurwitzUncontrollable_eq`,
  `Matrix.not_posDef_infiniteControllabilityGramian_hurwitzUncontrollable`.

## References

* Junaid Majeed Bhat, Gaëtan Cane, Cédric Bernardin, Abhishek Dhar, *Heat Transport in an
  Ordered Harmonic Chain in Presence of a Uniform Magnetic Field*, arXiv:2106.12069 (2021)
  (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology
open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Continuous Finite- and Infinite-Horizon Controllability Gramians -/

section GramianDefinitions

open scoped Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- The finite-horizon continuous-time controllability Gramian
`∫ v in 0..t, exp (v • A) * (B * Bᵀ) * exp (v • Aᵀ)` on `Matrix n n ℝ`. -/
def continuousControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) (t : ℝ) :
    Matrix n n ℝ :=
  ∫ v in (0 : ℝ)..t, NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)

/-- Definitional expansion of `Matrix.continuousControllabilityGramian`. -/
theorem continuousControllabilityGramian_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (t : ℝ) :
    continuousControllabilityGramian A B t =
      ∫ v in (0 : ℝ)..t, NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ) := rfl

/-- At horizon `t = 0`, the continuous controllability Gramian vanishes. -/
@[simp, grind =]
theorem continuousControllabilityGramian_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    continuousControllabilityGramian A B 0 = 0 := by
  simp [continuousControllabilityGramian_def]

/-- The infinite-horizon continuous-time controllability Gramian
`∫ v in Set.Ici 0, exp (v • A) * (B * Bᵀ) * exp (v • Aᵀ)` on `Matrix n n ℝ`. -/
def infiniteControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Matrix n n ℝ :=
  ∫ v in Set.Ici (0 : ℝ), NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)

/-- Definitional expansion of `Matrix.infiniteControllabilityGramian`. -/
theorem infiniteControllabilityGramian_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    infiniteControllabilityGramian A B =
      ∫ v in Set.Ici (0 : ℝ), NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ) :=
  rfl

/-- The Ornstein–Uhlenbeck transient covariance matrix
`exp (t • A) * S₀ * exp (t • Aᵀ) + continuousControllabilityGramian A B t`. -/
def ouCovariance (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S₀ : Matrix n n ℝ) (t : ℝ) :
    Matrix n n ℝ :=
  NormedSpace.exp (t • A) * S₀ * NormedSpace.exp (t • Aᵀ) +
    continuousControllabilityGramian A B t

/-- Definitional expansion of `Matrix.ouCovariance`. -/
theorem ouCovariance_def (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S₀ : Matrix n n ℝ) (t : ℝ) :
    ouCovariance A B S₀ t =
      NormedSpace.exp (t • A) * S₀ * NormedSpace.exp (t • Aᵀ) +
        continuousControllabilityGramian A B t := rfl

/-- At time `t = 0`, `Matrix.ouCovariance` reduces to the initial covariance `S₀`. -/
@[simp, grind =]
theorem ouCovariance_zero (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S₀ : Matrix n n ℝ) :
    ouCovariance A B S₀ 0 = S₀ := by
  simp [ouCovariance_def]

/-- Entrywise expansion of `Matrix.ouCovariance`. -/
@[simp, grind =]
theorem ouCovariance_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (S₀ : Matrix n n ℝ) (t : ℝ)
    (i j : n) :
    ouCovariance A B S₀ t i j =
      (NormedSpace.exp (t • A) * S₀ * NormedSpace.exp (t • Aᵀ)) i j +
        continuousControllabilityGramian A B t i j := rfl

end GramianDefinitions

/-! ### 2. Continuity, Derivatives, Symmetry, and Finite-Horizon Identities -/

section BasicProperties

open scoped Matrix.Norms.L2Operator

variable {n m : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_exp_smul_matrix (A : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_exp_smul_mul_exp_smul_transpose (A Q : Matrix n n ℝ) :
    Continuous fun t : ℝ ↦ NormedSpace.exp (t • A) * Q * NormedSpace.exp (t • Aᵀ) :=
  ((continuous_exp_smul_matrix A).mul continuous_const).mul (continuous_exp_smul_matrix Aᵀ)

private lemma intervalIntegrable_exp_smul_mul_exp_smul_transpose (A Q : Matrix n n ℝ)
    (a b : ℝ) :
    IntervalIntegrable
      (fun t : ℝ ↦ NormedSpace.exp (t • A) * Q * NormedSpace.exp (t • Aᵀ)) volume a b :=
  (continuous_exp_smul_mul_exp_smul_transpose A Q).intervalIntegrable a b

private lemma hasDerivAt_exp_smul_matrix (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const A t

private lemma hasDerivAt_exp_smul_matrix' (A : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const' A t

/-- **Matrix-exponential conjugation derivative (outer-factor form)**: the derivative of
`s ↦ exp (s • A) * Q * exp (s • Aᵀ)` at `t` equals
`A * (exp (t • A) * Q * exp (t • Aᵀ)) + (exp (t • A) * Q * exp (t • Aᵀ)) * Aᵀ`. -/
theorem hasDerivAt_exp_smul_mul_exp_smul_transpose (A Q : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * Q * NormedSpace.exp (s • Aᵀ))
      (A * (NormedSpace.exp (t • A) * Q * NormedSpace.exp (t • Aᵀ)) +
        (NormedSpace.exp (t • A) * Q * NormedSpace.exp (t • Aᵀ)) * Aᵀ) t := by
  have h := ((hasDerivAt_exp_smul_matrix' A t).mul_const Q).mul (hasDerivAt_exp_smul_matrix Aᵀ t)
  refine h.congr_deriv ?_
  simp only [Matrix.mul_assoc]

/-- **Matrix-exponential conjugation derivative (inner-factor form)**: the derivative of
`s ↦ exp (s • A) * Q * exp (s • Aᵀ)` at `t` equals
`exp (t • A) * (A * Q + Q * Aᵀ) * exp (t • Aᵀ)`. -/
theorem hasDerivAt_exp_smul_mul_exp_smul_transpose' (A Q : Matrix n n ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) * Q * NormedSpace.exp (s • Aᵀ))
      (NormedSpace.exp (t • A) * (A * Q + Q * Aᵀ) * NormedSpace.exp (t • Aᵀ)) t := by
  have h := ((hasDerivAt_exp_smul_matrix A t).mul_const Q).mul (hasDerivAt_exp_smul_matrix' Aᵀ t)
  refine h.congr_deriv ?_
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

private def entryCLM (i j : n) : Matrix n n ℝ →L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

private def transposeCLM : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  (Matrix.transposeLinearEquiv n n ℝ ℝ).toLinearMap.toContinuousLinearMap

private def quadFormCLM (v : n → ℝ) : Matrix n n ℝ →L[ℝ] ℝ :=
  { toFun := fun M ↦ v ⬝ᵥ M *ᵥ v
    map_add' := fun M N ↦ by rw [Matrix.add_mulVec, dotProduct_add]
    map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
    cont := Continuous.dotProduct continuous_const (continuous_id.matrix_mulVec continuous_const) }

private def lyapunovSylvesterCLM (A : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  { toFun := fun X ↦ A * X + X * Aᵀ
    map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]; abel
    map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply]
    cont := (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const) }

private def conjMatrixCLM (L R : Matrix n n ℝ) : Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  { toFun := fun X ↦ L * X * R
    map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
    cont := (continuous_const.mul continuous_id).mul continuous_const }

variable [Fintype m]

/-- Entrywise integral representation of `Matrix.continuousControllabilityGramian`. -/
theorem continuousControllabilityGramian_apply (A : Matrix n n ℝ) (B : Matrix n m ℝ) (t : ℝ)
    (i j : n) :
    continuousControllabilityGramian A B t i j =
      ∫ v in (0 : ℝ)..t,
        (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) i j := by
  rw [continuousControllabilityGramian_def]
  exact ((entryCLM i j).intervalIntegral_comp_comm
    (intervalIntegrable_exp_smul_mul_exp_smul_transpose A (B * Bᵀ) 0 t)).symm

/-- `Matrix.continuousControllabilityGramian A B` is everywhere differentiable with derivative
`t ↦ exp (t • A) * (B * Bᵀ) * exp (t • Aᵀ)`. -/
theorem hasDerivAt_continuousControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (t : ℝ) :
    HasDerivAt (continuousControllabilityGramian A B)
      (NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ)) t := by
  have hc := continuous_exp_smul_mul_exp_smul_transpose A (B * Bᵀ)
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Continuity of `t ↦ continuousControllabilityGramian A B t`. -/
theorem continuous_continuousControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    Continuous (continuousControllabilityGramian A B) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_continuousControllabilityGramian A B t).continuousAt

/-- Semigroup addition formula for the continuous controllability Gramian:
`G(s + t) = G(s) + exp (s • A) * G(t) * exp (s • Aᵀ)`. -/
theorem continuousControllabilityGramian_add (A : Matrix n n ℝ) (B : Matrix n m ℝ) (s t : ℝ) :
    continuousControllabilityGramian A B (s + t) =
      continuousControllabilityGramian A B s +
        NormedSpace.exp (s • A) * continuousControllabilityGramian A B t *
          NormedSpace.exp (s • Aᵀ) := by
  let f : ℝ → Matrix n n ℝ :=
    fun v ↦ NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)
  have hf_int : ∀ a b, IntervalIntegrable f volume a b :=
    fun a b ↦ intervalIntegrable_exp_smul_mul_exp_smul_transpose A (B * Bᵀ) a b
  have hsplit : ∫ v in (0 : ℝ)..s + t, f v = (∫ v in (0 : ℝ)..s, f v) + ∫ v in s..s + t, f v :=
    (intervalIntegral.integral_add_adjacent_intervals (hf_int 0 s) (hf_int s (s + t))).symm
  have hshift : ∫ v in s..s + t, f v = ∫ u in (0 : ℝ)..t, f (s + u) := by
    have h := intervalIntegral.integral_comp_add_left f s (a := 0) (b := t)
    simpa only [add_zero] using h.symm
  let Lconj := conjMatrixCLM (NormedSpace.exp (s • A)) (NormedSpace.exp (s • Aᵀ))
  have hconj : Lconj (continuousControllabilityGramian A B t) =
      ∫ u in (0 : ℝ)..t, Lconj (f u) := by
    rw [continuousControllabilityGramian_def]
    exact (Lconj.intervalIntegral_comp_comm (hf_int 0 t)).symm
  have hLconj_eq : ∀ u : ℝ, Lconj (f u) = f (s + u) := fun u ↦ by
    change NormedSpace.exp (s • A) * f u * NormedSpace.exp (s • Aᵀ) = f (s + u)
    have hexpL : NormedSpace.exp ((s + u) • A) =
        NormedSpace.exp (s • A) * NormedSpace.exp (u • A) := by
      rw [add_smul]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left s).smul_right u)
    have hexpR : NormedSpace.exp ((s + u) • Aᵀ) =
        NormedSpace.exp (u • Aᵀ) * NormedSpace.exp (s • Aᵀ) := by
      rw [add_smul, add_comm]
      exact Matrix.exp_add_of_commute _ _ (((Commute.refl Aᵀ).smul_left u).smul_right s)
    dsimp only [f]
    rw [hexpL, hexpR]
    simp only [Matrix.mul_assoc]
  rw [continuousControllabilityGramian_def, hsplit, hshift]
  have hrhs : NormedSpace.exp (s • A) * continuousControllabilityGramian A B t *
      NormedSpace.exp (s • Aᵀ) = Lconj (continuousControllabilityGramian A B t) := rfl
  rw [hrhs, hconj]
  congr 1
  exact intervalIntegral.integral_congr fun u _ ↦ (hLconj_eq u).symm

/-- Transposing `Matrix.continuousControllabilityGramian` leaves it unchanged. -/
@[simp]
theorem transpose_continuousControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (t : ℝ) :
    (continuousControllabilityGramian A B t)ᵀ = continuousControllabilityGramian A B t := by
  rw [continuousControllabilityGramian_def]
  have h := (transposeCLM (n := n)).intervalIntegral_comp_comm
    (intervalIntegrable_exp_smul_mul_exp_smul_transpose A (B * Bᵀ) 0 t)
  change transposeCLM (∫ v in (0 : ℝ)..t, _) = _
  rw [← h]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  change (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ))ᵀ =
    NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose,
    ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc]

/-- The finite-horizon continuous controllability Gramian is symmetric. -/
theorem isSymm_continuousControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) (t : ℝ) :
    (continuousControllabilityGramian A B t).IsSymm :=
  transpose_continuousControllabilityGramian A B t

private lemma quadForm_exp_mul_transpose (A : Matrix n n ℝ) (B : Matrix n m ℝ) (s : ℝ)
    (v : n → ℝ) :
    v ⬝ᵥ ((NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ)) *ᵥ v) =
      (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) ⬝ᵥ
        (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) := by
  calc v ⬝ᵥ ((NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ)) *ᵥ v)
      = v ⬝ᵥ (NormedSpace.exp (s • A) *ᵥ ((B * Bᵀ) *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v))) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = ((NormedSpace.exp (s • A))ᵀ *ᵥ v) ⬝ᵥ ((B * Bᵀ) *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    _ = (NormedSpace.exp (s • Aᵀ) *ᵥ v) ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v))) := by
          rw [← Matrix.exp_transpose, Matrix.transpose_smul, ← Matrix.mulVec_mulVec]
    _ = (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

/-- Quadratic-form integral identity for `Matrix.continuousControllabilityGramian`:
`v ⬝ᵥ G(t) *ᵥ v = ∫ s in 0..t, (Bᵀ *ᵥ (exp (s • Aᵀ) *ᵥ v)) ⬝ᵥ (Bᵀ *ᵥ (exp (s • Aᵀ) *ᵥ v))`. -/
theorem dotProduct_continuousControllabilityGramian_mulVec (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (t : ℝ) (v : n → ℝ) :
    v ⬝ᵥ (continuousControllabilityGramian A B t *ᵥ v) =
      ∫ s in (0 : ℝ)..t,
        (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) := by
  rw [continuousControllabilityGramian_def]
  have h := (quadFormCLM v).intervalIntegral_comp_comm
    (intervalIntegrable_exp_smul_mul_exp_smul_transpose A (B * Bᵀ) 0 t)
  change quadFormCLM v (∫ s in (0 : ℝ)..t, _) = _
  rw [← h]
  exact intervalIntegral.integral_congr fun s _ ↦ quadForm_exp_mul_transpose A B s v

/-- For `0 ≤ t`, the finite-horizon continuous controllability Gramian is positive semidefinite. -/
theorem posSemidef_continuousControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    (continuousControllabilityGramian A B t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun v ↦ ?_⟩
  rw [star_trivial, dotProduct_continuousControllabilityGramian_mulVec]
  exact intervalIntegral.integral_nonneg ht fun s _ ↦ dotProduct_self_nonneg _

/-- Loewner monotonicity of `Matrix.continuousControllabilityGramian`: for `s ≤ t`,
`G(t) - G(s)` is positive semidefinite. -/
theorem posSemidef_continuousControllabilityGramian_sub_of_le (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) {s t : ℝ} (hst : s ≤ t) :
    (continuousControllabilityGramian A B t -
      continuousControllabilityGramian A B s).PosSemidef := by
  have hdiff : continuousControllabilityGramian A B t - continuousControllabilityGramian A B s =
      ∫ v in s..t, NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ) := by
    rw [continuousControllabilityGramian_def, continuousControllabilityGramian_def]
    exact (intervalIntegral.integral_interval_sub_left
      (intervalIntegrable_exp_smul_mul_exp_smul_transpose A (B * Bᵀ) 0 t)
      (intervalIntegrable_exp_smul_mul_exp_smul_transpose A (B * Bᵀ) 0 s))
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  · rw [star_trivial, hdiff]
    have hint := (quadFormCLM v).intervalIntegral_comp_comm
      (intervalIntegrable_exp_smul_mul_exp_smul_transpose A (B * Bᵀ) s t)
    have hq : v ⬝ᵥ (∫ v_1 in s..t,
        NormedSpace.exp (v_1 • A) * (B * Bᵀ) * NormedSpace.exp (v_1 • Aᵀ)) *ᵥ v =
        quadFormCLM v (∫ v_1 in s..t,
          NormedSpace.exp (v_1 • A) * (B * Bᵀ) * NormedSpace.exp (v_1 • Aᵀ)) := rfl
    rw [hq, ← hint]
    refine intervalIntegral.integral_nonneg hst fun u _ ↦ ?_
    change 0 ≤ v ⬝ᵥ ((NormedSpace.exp (u • A) * (B * Bᵀ) * NormedSpace.exp (u • Aᵀ)) *ᵥ v)
    rw [quadForm_exp_mul_transpose]
    exact dotProduct_self_nonneg _

/-- **Finite-horizon continuous Lyapunov FTC identity**:
`A * G(t) + G(t) * Aᵀ = exp (t • A) * (B * Bᵀ) * exp (t • Aᵀ) - B * Bᵀ`. -/
theorem mul_continuousControllabilityGramian_add_mul_transpose (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (t : ℝ) :
    A * continuousControllabilityGramian A B t + continuousControllabilityGramian A B t * Aᵀ =
      NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ) - B * Bᵀ := by
  have hcomm := (lyapunovSylvesterCLM A).intervalIntegral_comp_comm
    (intervalIntegrable_exp_smul_mul_exp_smul_transpose A (B * Bᵀ) 0 t)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) * (B * Bᵀ) * NormedSpace.exp (r • Aᵀ))
        (lyapunovSylvesterCLM A (NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ)))
        s := fun s _ ↦ hasDerivAt_exp_smul_mul_exp_smul_transpose A (B * Bᵀ) s
  have hint : IntervalIntegrable
      (fun s : ℝ ↦
        lyapunovSylvesterCLM A (NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ)))
      volume 0 t :=
    ((lyapunovSylvesterCLM A).continuous.comp
      (continuous_exp_smul_mul_exp_smul_transpose A (B * Bᵀ))).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hlhs : A * continuousControllabilityGramian A B t +
      continuousControllabilityGramian A B t * Aᵀ =
      lyapunovSylvesterCLM A (continuousControllabilityGramian A B t) := rfl
  rw [hlhs, continuousControllabilityGramian_def, ← hcomm, hftc]
  simp

end BasicProperties

/-! ### 3. Hurwitz Stability, Exponential Decay, Infinite-Horizon Gramian, and Lyapunov Equations -/

section HurwitzTheory

variable {n m : Type*} [Fintype n] [DecidableEq n]

/-- Transposing a Hurwitz-stable real matrix preserves Hurwitz stability. -/
theorem IsHurwitzStable.transpose {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) :
    Aᵀ.IsHurwitzStable :=
  (isHurwitzStable_transpose_iff A).mpr hA

open scoped Matrix.Norms.L2Operator in
/-- **L²-operator exponential decay for Hurwitz-stable matrices**: if `A` is Hurwitz stable, there
exist `K > 0` and `α > 0` such that `‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-α * t)` for all
`t ≥ 0` in the `Matrix.Norms.L2Operator` norm. -/
theorem IsHurwitzStable.exists_l2_opNorm_exp_smul_le {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    ∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ t : ℝ, 0 ≤ t → ‖NormedSpace.exp (t • A)‖ ≤ K * Real.exp (-α * t) := by
  obtain ⟨K₀, α, hK₀, hα, hdecay⟩ := hA.exists_exp_decay
  let C : ℝ := (Real.sqrt (Fintype.card n : ℝ) + 1) * K₀
  have hC : 0 < C := mul_pos (by positivity) hK₀
  refine ⟨C, α, hC, hα, fun t ht ↦ ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  let e : ℝ → n → ℝ := fun s ↦ NormedSpace.exp (s • A) *ᵥ v.ofLp
  have he : ∀ s : ℝ, HasDerivAt e (A *ᵥ e s) s := fun s ↦ by
    let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
      { toFun := fun M ↦ M *ᵥ v.ofLp
        map_add' := fun M N ↦ Matrix.add_mulVec M N v.ofLp
        map_smul' := fun c M ↦ Matrix.smul_mulVec c M v.ofLp
        cont := continuous_id.matrix_mulVec continuous_const }
    have hAexp : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A))
        (A * NormedSpace.exp (s • A)) s := by
      let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
      exact hasDerivAt_exp_smul_const' A s
    have hM := L.hasFDerivAt.comp_hasDerivAt s hAexp
    refine hM.congr_deriv ?_
    simp [L, e, Matrix.mulVec_mulVec]
  have hbound : ‖e t‖ ≤ K₀ * Real.exp (-α * t) * ‖e 0‖ := hdecay t ht e he
  have he0 : ‖e 0‖ ≤ ‖v‖ := by
    have hv0 : e 0 = v.ofLp := by simp [e]
    rw [hv0, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
    intro i
    exact PiLp.norm_apply_le v i
  have hnorm_sq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v‖ ^ 2 ≤
      (Fintype.card n : ℝ) * ‖e t‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : n, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v) i‖ ^ 2 ≤
        ‖e t‖ ^ 2 := fun i ↦ by
      have hi : (Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v) i = e t i := by
        rw [Matrix.ofLp_toEuclideanCLM]
      rw [hi]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm (e t) i) 2
    calc ∑ i : n, ‖(Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v) i‖ ^ 2
        ≤ ∑ _i : n, ‖e t‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (Fintype.card n : ℝ) * ‖e t‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hnorm_le : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v‖ ≤
      Real.sqrt (Fintype.card n : ℝ) * ‖e t‖ := by
    have hsq := Real.sqrt_le_sqrt hnorm_sq
    rwa [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsq
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • A)) v‖
      ≤ Real.sqrt (Fintype.card n : ℝ) * ‖e t‖ := hnorm_le
    _ ≤ (Real.sqrt (Fintype.card n : ℝ) + 1) * ‖e t‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ ≤ (Real.sqrt (Fintype.card n : ℝ) + 1) * (K₀ * Real.exp (-α * t) * ‖e 0‖) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ (Real.sqrt (Fintype.card n : ℝ) + 1) * (K₀ * Real.exp (-α * t) * ‖v‖) := by
        gcongr
    _ = C * Real.exp (-α * t) * ‖v‖ := by dsimp [C]; ring

/-- Under Hurwitz stability, `NormedSpace.exp (t • A)` converges to `0` as `t → +∞`. -/
theorem IsHurwitzStable.tendsto_exp_smul_atTop_zero {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) :
    Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A)) atTop (𝓝 0) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  refine squeeze_zero_norm' (a := fun t : ℝ ↦ K * Real.exp (-α * t)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    open scoped Matrix.Norms.L2Operator in
    exact (Matrix.norm_apply_le_l2_opNorm (NormedSpace.exp (t • A)) i j).trans (hdecay t ht)
  · have harg : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.2 hα)
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp harg).const_mul K

open scoped Matrix.Norms.L2Operator in
/-- For any Hurwitz-stable `A` and any matrix `Q : Matrix n n ℝ`, the integrand
`v ↦ exp (v • A) * Q * exp (v • Aᵀ)` is Bochner integrable on `Set.Ici 0`. -/
theorem IsHurwitzStable.integrableOn_exp_smul_mul_exp_smul_transpose {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (Q : Matrix n n ℝ) :
    IntegrableOn (fun v : ℝ ↦ NormedSpace.exp (v • A) * Q * NormedSpace.exp (v • Aᵀ))
      (Set.Ici (0 : ℝ)) := by
  obtain ⟨K, α, _, hα, hdecay⟩ := hA.exists_l2_opNorm_exp_smul_le
  have hcont := continuous_exp_smul_mul_exp_smul_transpose A Q
  have hdom_ioi : IntegrableOn (fun v : ℝ ↦ (K ^ 2 * ‖Q‖) * Real.exp (-(2 * α) * v))
      (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(2 * α)) (by linarith) 0).const_mul (K ^ 2 * ‖Q‖)
  have hdom : IntegrableOn (fun v : ℝ ↦ (K ^ 2 * ‖Q‖) * Real.exp (-(2 * α) * v))
      (Set.Ici (0 : ℝ)) :=
    (integrableOn_Ici_iff_integrableOn_Ioi).mpr hdom_ioi
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with v hv
  have hv0 : 0 ≤ v := hv
  have hL : ‖NormedSpace.exp (v • A)‖ ≤ K * Real.exp (-α * v) := hdecay v hv0
  have hR : ‖NormedSpace.exp (v • Aᵀ)‖ ≤ K * Real.exp (-α * v) := by
    rw [← Matrix.transpose_smul, Matrix.exp_transpose]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.l2_opNorm_conjTranspose (NormedSpace.exp (v • A))).le.trans hL
  have hexp : Real.exp (-α * v) * Real.exp (-α * v) = Real.exp (-(2 * α) * v) := by
    rw [← Real.exp_add]; congr 1; ring
  calc ‖NormedSpace.exp (v • A) * Q * NormedSpace.exp (v • Aᵀ)‖
      ≤ ‖NormedSpace.exp (v • A) * Q‖ * ‖NormedSpace.exp (v • Aᵀ)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖NormedSpace.exp (v • A)‖ * ‖Q‖) * ‖NormedSpace.exp (v • Aᵀ)‖ :=
        mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ ((K * Real.exp (-α * v)) * ‖Q‖) * (K * Real.exp (-α * v)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hL (norm_nonneg _)) hR (norm_nonneg _)
          (by positivity)
    _ = (K ^ 2 * ‖Q‖) * Real.exp (-(2 * α) * v) := by rw [← hexp]; ring

section InfiniteGramian

variable [Fintype m]

/-- Under Hurwitz stability, `continuousControllabilityGramian A B t` converges to
`infiniteControllabilityGramian A B` as `t → +∞`. -/
theorem IsHurwitzStable.tendsto_continuousControllabilityGramian {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    Tendsto (continuousControllabilityGramian A B) atTop
      (𝓝 (infiniteControllabilityGramian A B)) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_pi_nhds.2 fun j ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  have hint_ici := hA.integrableOn_exp_smul_mul_exp_smul_transpose (B * Bᵀ)
  open scoped Matrix.Norms.L2Operator in
  have hint_ioi := (integrableOn_Ici_iff_integrableOn_Ioi).mp hint_ici
  open scoped Matrix.Norms.L2Operator in
  have hlim := ((entryCLM i j).continuous.continuousAt.tendsto).comp
    (intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint_ioi tendsto_id)
  have h_eq : (fun t : ℝ ↦ entryCLM i j
      (∫ v in (0 : ℝ)..t, NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ))) =
      fun t : ℝ ↦ continuousControllabilityGramian A B t i j := by
    funext t
    rw [continuousControllabilityGramian_def]
    rfl
  have h_inf : entryCLM i j (∫ v in Set.Ioi (0 : ℝ),
      NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) =
      infiniteControllabilityGramian A B i j := by
    rw [infiniteControllabilityGramian_def, integral_Ici_eq_integral_Ioi]
    rfl
  simpa only [Function.comp_def, id_eq, h_eq, h_inf] using hlim

/-- Under Hurwitz stability, entrywise integral representation of
`Matrix.infiniteControllabilityGramian`. -/
theorem IsHurwitzStable.infiniteControllabilityGramian_apply {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (i j : n) :
    infiniteControllabilityGramian A B i j =
      ∫ v in Set.Ici (0 : ℝ),
        (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)) i j := by
  open scoped Matrix.Norms.L2Operator in
  have hf := hA.integrableOn_exp_smul_mul_exp_smul_transpose (B * Bᵀ)
  open scoped Matrix.Norms.L2Operator in
  rw [infiniteControllabilityGramian_def]
  open scoped Matrix.Norms.L2Operator in
  exact ((entryCLM i j).integral_comp_comm hf).symm

/-- Transposing `Matrix.infiniteControllabilityGramian` leaves it unchanged. -/
@[simp]
theorem transpose_infiniteControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (infiniteControllabilityGramian A B)ᵀ = infiniteControllabilityGramian A B := by
  open scoped Matrix.Norms.L2Operator in
  let f : ℝ → Matrix n n ℝ :=
    fun v ↦ NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)
  open scoped Matrix.Norms.L2Operator in
  by_cases hf : IntegrableOn f (Set.Ici 0)
  · rw [infiniteControllabilityGramian_def]
    have h := (transposeCLM (n := n)).integral_comp_comm hf
    change transposeCLM (∫ v in Set.Ici (0 : ℝ), f v) = _
    rw [← h]
    refine setIntegral_congr_fun measurableSet_Ici fun v _ ↦ ?_
    change (NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ))ᵀ =
      NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.exp_transpose,
      ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
      Matrix.transpose_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.mul_assoc]
  · open scoped Matrix.Norms.L2Operator in
    have hzero : infiniteControllabilityGramian A B = 0 := integral_undef hf
    rw [hzero, Matrix.transpose_zero]

/-- The infinite-horizon continuous controllability Gramian is symmetric. -/
theorem isSymm_infiniteControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (infiniteControllabilityGramian A B).IsSymm :=
  transpose_infiniteControllabilityGramian A B

/-- Under Hurwitz stability, the quadratic form of `infiniteControllabilityGramian A B` equals the
improper integral of `‖Bᵀ *ᵥ (exp (s • Aᵀ) *ᵥ v)‖₂ ^ 2` on `[0, ∞)`. -/
theorem IsHurwitzStable.dotProduct_infiniteControllabilityGramian_mulVec {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (v : n → ℝ) :
    v ⬝ᵥ (infiniteControllabilityGramian A B *ᵥ v) =
      ∫ s in Set.Ici (0 : ℝ),
        (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) := by
  open scoped Matrix.Norms.L2Operator in
  have hf := hA.integrableOn_exp_smul_mul_exp_smul_transpose (B * Bᵀ)
  open scoped Matrix.Norms.L2Operator in
  rw [infiniteControllabilityGramian_def]
  open scoped Matrix.Norms.L2Operator in
  have h := (quadFormCLM v).integral_comp_comm hf
  open scoped Matrix.Norms.L2Operator in
  change quadFormCLM v (∫ s in Set.Ici (0 : ℝ), _) = _
  rw [← h]
  exact setIntegral_congr_fun measurableSet_Ici fun s _ ↦ quadForm_exp_mul_transpose A B s v

/-- The infinite-horizon continuous controllability Gramian is positive semidefinite. -/
theorem posSemidef_infiniteControllabilityGramian (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (infiniteControllabilityGramian A B).PosSemidef := by
  open scoped Matrix.Norms.L2Operator in
  let f : ℝ → Matrix n n ℝ :=
    fun v ↦ NormedSpace.exp (v • A) * (B * Bᵀ) * NormedSpace.exp (v • Aᵀ)
  open scoped Matrix.Norms.L2Operator in
  by_cases hf : IntegrableOn f (Set.Ici 0)
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial], fun v ↦ ?_⟩
    rw [star_trivial]
    have hq := (quadFormCLM v).integral_comp_comm hf
    have hval : v ⬝ᵥ infiniteControllabilityGramian A B *ᵥ v =
        quadFormCLM v (∫ x in Set.Ici (0 : ℝ), f x) := rfl
    rw [hval, ← hq]
    refine setIntegral_nonneg measurableSet_Ici fun s _ ↦ ?_
    change 0 ≤ v ⬝ᵥ ((NormedSpace.exp (s • A) * (B * Bᵀ) * NormedSpace.exp (s • Aᵀ)) *ᵥ v)
    rw [quadForm_exp_mul_transpose]
    exact dotProduct_self_nonneg _
  · open scoped Matrix.Norms.L2Operator in
    have hzero : infiniteControllabilityGramian A B = 0 := integral_undef hf
    rw [hzero]
    exact Matrix.PosSemidef.zero

/-- Under Hurwitz stability,
`infiniteControllabilityGramian A B - continuousControllabilityGramian A B t` is positive
semidefinite for every `t : ℝ`. -/
theorem IsHurwitzStable.posSemidef_infiniteControllabilityGramian_sub {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) (t : ℝ) :
    (infiniteControllabilityGramian A B - continuousControllabilityGramian A B t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  · rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]
    have hqcont : Continuous fun M : Matrix n n ℝ ↦ v ⬝ᵥ M *ᵥ v :=
      continuous_const.dotProduct
        ((continuous_id : Continuous fun M : Matrix n n ℝ ↦ M).matrix_mulVec continuous_const)
    have hlim : Tendsto (fun s : ℝ ↦ v ⬝ᵥ continuousControllabilityGramian A B s *ᵥ v)
        atTop (𝓝 (v ⬝ᵥ infiniteControllabilityGramian A B *ᵥ v)) :=
      hqcont.continuousAt.tendsto.comp (hA.tendsto_continuousControllabilityGramian B)
    refine ge_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop t] with s hts
    have hpsd := posSemidef_continuousControllabilityGramian_sub_of_le A B hts
    have hnn := hpsd.dotProduct_mulVec_nonneg v
    rwa [star_trivial, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hnn

/-- **Continuous Lyapunov equation for the infinite-horizon controllability Gramian**:
if `A` is Hurwitz stable, then `A * G_∞ + G_∞ * Aᵀ = -(B * Bᵀ)`. -/
theorem IsHurwitzStable.mul_infiniteControllabilityGramian_add_mul_transpose {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    A * infiniteControllabilityGramian A B + infiniteControllabilityGramian A B * Aᵀ =
      -(B * Bᵀ) := by
  have hsylv_cont : Continuous fun X : Matrix n n ℝ ↦ A * X + X * Aᵀ :=
    (continuous_const.mul continuous_id).add (continuous_id.mul continuous_const)
  have hlhs :
      Tendsto (fun t : ℝ ↦
        A * continuousControllabilityGramian A B t + continuousControllabilityGramian A B t * Aᵀ)
        atTop (𝓝 (A * infiniteControllabilityGramian A B +
          infiniteControllabilityGramian A B * Aᵀ)) :=
    hsylv_cont.continuousAt.tendsto.comp (hA.tendsto_continuousControllabilityGramian B)
  have hrhs :
      Tendsto (fun t : ℝ ↦
        NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ) - B * Bᵀ)
        atTop (𝓝 (-(B * Bᵀ))) := by
    have h1 := hA.tendsto_exp_smul_atTop_zero
    have h2 := hA.transpose.tendsto_exp_smul_atTop_zero
    have hprod : Tendsto
        (fun t : ℝ ↦ NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ))
        atTop (𝓝 (0 * (B * Bᵀ) * 0)) :=
      (h1.mul tendsto_const_nhds).mul h2
    simpa [Matrix.zero_mul, Matrix.mul_zero, zero_sub] using hprod.sub tendsto_const_nhds
  have heq :
      (fun t : ℝ ↦
        A * continuousControllabilityGramian A B t + continuousControllabilityGramian A B t * Aᵀ) =
      (fun t : ℝ ↦
        NormedSpace.exp (t • A) * (B * Bᵀ) * NormedSpace.exp (t • Aᵀ) - B * Bᵀ) :=
    funext (mul_continuousControllabilityGramian_add_mul_transpose A B)
  rw [heq] at hlhs
  exact tendsto_nhds_unique hlhs hrhs

end InfiniteGramian

/-- **Homogeneous continuous Lyapunov uniqueness for Hurwitz-stable matrices**: if `A` is Hurwitz
stable and `A * X + X * Aᵀ = 0`, then `X = 0`. -/
theorem IsHurwitzStable.eq_zero_of_mul_add_mul_transpose_eq_zero {A X : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hX : A * X + X * Aᵀ = 0) : X = 0 := by
  let f : ℝ → Matrix n n ℝ :=
    fun t ↦ NormedSpace.exp (t • A) * X * NormedSpace.exp (t • Aᵀ)
  have hf_const : ∀ t : ℝ, f t = f 0 := by
    open scoped Matrix.Norms.L2Operator in
    have hf_deriv : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
      have hd := hasDerivAt_exp_smul_mul_exp_smul_transpose' A X s
      rwa [hX, Matrix.mul_zero, Matrix.zero_mul] at hd
    exact fun t ↦ is_const_of_deriv_eq_zero (fun s ↦ (hf_deriv s).differentiableAt)
      (fun s ↦ (hf_deriv s).deriv) t 0
  have hlim : Tendsto f atTop (𝓝 0) := by
    have h1 := hA.tendsto_exp_smul_atTop_zero
    have h2 := hA.transpose.tendsto_exp_smul_atTop_zero
    simpa [f, Matrix.zero_mul, Matrix.mul_zero] using (h1.mul tendsto_const_nhds).mul h2
  have hf0 : f 0 = X := by simp [f]
  have hlim' : Tendsto (fun _ : ℝ ↦ X) atTop (𝓝 0) :=
    hlim.congr fun t ↦ by rw [hf_const t, hf0]
  exact tendsto_const_nhds_iff.mp hlim'

/-- **Uniqueness of solutions to the continuous Lyapunov equation for Hurwitz-stable matrices**:
if `A * X₁ + X₁ * Aᵀ = A * X₂ + X₂ * Aᵀ` and `A` is Hurwitz stable, then `X₁ = X₂`. -/
theorem IsHurwitzStable.eq_of_mul_add_mul_transpose_eq {A X₁ X₂ : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (h : A * X₁ + X₁ * Aᵀ = A * X₂ + X₂ * Aᵀ) : X₁ = X₂ := by
  refine sub_eq_zero.mp (hA.eq_zero_of_mul_add_mul_transpose_eq_zero ?_)
  rw [Matrix.mul_sub, Matrix.sub_mul, sub_add_sub_comm, h, sub_self]

/-- Any solution `X` of `A * X + X * Aᵀ = -(B * Bᵀ)` for Hurwitz-stable `A` coincides with
`infiniteControllabilityGramian A B`. -/
theorem IsHurwitzStable.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq [Fintype m]
    {A X : Matrix n n ℝ} {B : Matrix n m ℝ} (hA : A.IsHurwitzStable)
    (hX : A * X + X * Aᵀ = -(B * Bᵀ)) :
    X = infiniteControllabilityGramian A B :=
  hA.eq_of_mul_add_mul_transpose_eq
    (hX.trans (hA.mul_infiniteControllabilityGramian_add_mul_transpose B).symm)

/-- **Existence and uniqueness of the continuous Lyapunov solution for Hurwitz-stable `A`**:
for any `B`, there exists a unique `X` solving `A * X + X * Aᵀ = -(B * Bᵀ)`. -/
theorem IsHurwitzStable.existsUnique_mul_add_mul_transpose_eq_neg_mul_transpose [Fintype m]
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    ∃! X : Matrix n n ℝ, A * X + X * Aᵀ = -(B * Bᵀ) :=
  ⟨infiniteControllabilityGramian A B,
    hA.mul_infiniteControllabilityGramian_add_mul_transpose B,
    fun _ hX ↦ hA.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq hX⟩

end HurwitzTheory

/-! ### 4. Kalman Controllability and Positive Definiteness of Continuous Gramians -/

section KalmanPosDefHelpers

variable {n m : Type*} [Fintype n] [DecidableEq n]

private lemma continuous_exp_smul_matrix_pi (A : Matrix n n ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • A) := by
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  open scoped Matrix.Norms.L2Operator in
  exact (entryCLM i j).continuous.comp (continuous_exp_smul_matrix A)

private lemma forall_pow_mulVec_eq_zero_of_exp_zero_on_Ioo {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {v : n → ℝ} {t : ℝ} (ht : 0 < t)
    (hzero : ∀ s ∈ Set.Icc (0 : ℝ) t, Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v) = 0) :
    ∀ k : ℕ, (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp ((t / 2) • Aᵀ) *ᵥ v) = 0 := by
  have hIoo : ∀ k : ℕ, ∀ s ∈ Set.Ioo (0 : ℝ) t,
      (Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v) = 0 := by
    intro k
    induction k with
    | zero =>
      intro s hs
      simpa [pow_zero, Matrix.mul_one] using hzero s ⟨hs.1.le, hs.2.le⟩
    | succ k ih =>
      intro s hs
      ext j
      open scoped Matrix.Norms.L2Operator in
      let g : ℝ → ℝ := fun r ↦ ((Bᵀ * Aᵀ ^ k) *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) j
      open scoped Matrix.Norms.L2Operator in
      let L : Matrix n n ℝ →L[ℝ] ℝ :=
        { toFun := fun M ↦ ((Bᵀ * Aᵀ ^ k) *ᵥ (M *ᵥ v)) j
          map_add' := fun M N ↦ by rw [Matrix.add_mulVec, Matrix.mulVec_add, Pi.add_apply]
          map_smul' := fun c M ↦ by
            rw [Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply, RingHom.id_apply]
          cont :=
            (continuous_apply j).comp
              (continuous_const.matrix_mulVec
                ((continuous_id : Continuous (fun M : Matrix n n ℝ ↦ M)).matrix_mulVec
                  continuous_const)) }
      open scoped Matrix.Norms.L2Operator in
      have hderiv :
          HasDerivAt g (((Bᵀ * Aᵀ ^ (k + 1)) *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) j) s := by
        have hM := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_matrix' Aᵀ s)
        refine hM.congr_deriv ?_
        dsimp [L]
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          Matrix.mul_assoc Bᵀ, ← pow_succ]
      have hev : g =ᶠ[𝓝 s] 0 := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
        exact congrFun (ih r hr) j
      have hzero_deriv : HasDerivAt g 0 s :=
        (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev
      exact hderiv.unique hzero_deriv
  intro k
  exact hIoo k (t / 2) ⟨by linarith, by linarith⟩

private lemma exp_mulVec_eq_zero_of_unobservable {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    {v : n → ℝ} (hv : ∀ k : ℕ, (Bᵀ * Aᵀ ^ k) *ᵥ v = 0) (s : ℝ) :
    Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v) = 0 := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix n n ℝ →L[ℝ] (m → ℝ) :=
    { toFun := fun M ↦ Bᵀ *ᵥ (M *ᵥ v)
      map_add' := fun M N ↦ by rw [Matrix.add_mulVec, Matrix.mulVec_add]
      map_smul' := fun c M ↦ by rw [Matrix.smul_mulVec, Matrix.mulVec_smul, RingHom.id_apply]
      cont :=
        continuous_const.matrix_mulVec
          ((continuous_id : Continuous (fun M : Matrix n n ℝ ↦ M)).matrix_mulVec
            continuous_const) }
  open scoped Matrix.Norms.L2Operator in
  have hsum : HasSum
      (fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((s • Aᵀ) ^ k)) (NormedSpace.exp (s • Aᵀ)) := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (s • Aᵀ)
  open scoped Matrix.Norms.L2Operator in
  have hsumL := hsum.map L.toAddMonoidHom L.continuous
  have hzero : (L.toAddMonoidHom ∘ fun k : ℕ ↦ (k.factorial⁻¹ : ℚ) • ((s • Aᵀ) ^ k)) = 0 := by
    funext k
    change Bᵀ *ᵥ (((k.factorial⁻¹ : ℚ) • ((s • Aᵀ) ^ k)) *ᵥ v) = 0
    rw [smul_pow, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, hv k, smul_zero, smul_zero]
  rw [hzero] at hsumL
  exact hsumL.unique hasSum_zero

end KalmanPosDefHelpers

section KalmanPosDef

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- **Kalman controllability equivalence for the finite-horizon continuous Gramian**: for `0 < t`,
`(continuousControllabilityGramian A B t).PosDef` if and only if `(A, B)` is controllable. Holds
unconditionally including on `IsEmpty n` (where both sides are vacuously true). -/
theorem posDef_continuousControllabilityGramian_iff (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    {t : ℝ} (ht : 0 < t) :
    (continuousControllabilityGramian A B t).PosDef ↔ A.IsControllable B := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  constructor
  · intro hpd v hv
    have hq : v ⬝ᵥ (continuousControllabilityGramian A B t *ᵥ v) = 0 := by
      rw [dotProduct_continuousControllabilityGramian_mulVec]
      have hfun : (fun s : ℝ ↦
          (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) ⬝ᵥ
            (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v))) = fun _ ↦ 0 := by
        funext s
        rw [exp_mulVec_eq_zero_of_unobservable hv s, dotProduct_zero]
      rw [hfun]
      simp
    exact (hpd.posSemidef.dotProduct_mulVec_zero_iff (x := v)).mp (by simpa [star_trivial] using hq)
      |> fun hM ↦ hpd.mulVec_injective (by simpa using hM)
  · intro hobs
    refine (posSemidef_continuousControllabilityGramian A B
      ht.le).posDef_iff_mulVec_injective.mpr ?_
    intro v₁ v₂ hv₁₂
    rw [← sub_eq_zero]
    set v : n → ℝ := v₁ - v₂
    have hv : continuousControllabilityGramian A B t *ᵥ v = 0 := by
      dsimp [v]
      rw [Matrix.mulVec_sub, hv₁₂, sub_self]
    have hq : v ⬝ᵥ (continuousControllabilityGramian A B t *ᵥ v) = 0 := by
      rw [hv, dotProduct_zero]
    rw [dotProduct_continuousControllabilityGramian_mulVec] at hq
    let φ : ℝ → ℝ := fun s ↦
      (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) ⬝ᵥ (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v))
    have hφ_cont : Continuous φ := by
      have hBexp : Continuous fun s : ℝ ↦ Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v) :=
        continuous_const.matrix_mulVec
          ((continuous_exp_smul_matrix_pi Aᵀ).matrix_mulVec continuous_const)
      exact hBexp.dotProduct hBexp
    have hφ_zero : ∀ s ∈ Set.Icc (0 : ℝ) t, φ s = 0 := by
      intro s hs
      by_contra hne
      have hlt_int : (∫ r in (0 : ℝ)..t, (0 : ℝ)) < ∫ r in (0 : ℝ)..t, φ r :=
        intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht
          continuousOn_const hφ_cont.continuousOn (fun r _ ↦ dotProduct_self_nonneg _)
          ⟨s, hs, lt_of_le_of_ne (dotProduct_self_nonneg _) (Ne.symm hne)⟩
      have hzero_int : (∫ r in (0 : ℝ)..t, (0 : ℝ)) = 0 := by simp
      have hpos : 0 < ∫ r in (0 : ℝ)..t, φ r := by linarith
      change 0 < ∫ r in (0 : ℝ)..t,
        (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) ⬝ᵥ
          (Bᵀ *ᵥ (NormedSpace.exp (r • Aᵀ) *ᵥ v)) at hpos
      linarith
    have hB_zero : ∀ s ∈ Set.Icc (0 : ℝ) t, Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v) = 0 :=
      fun s hs ↦ dotProduct_self_eq_zero.mp (hφ_zero s hs)
    have hpow := forall_pow_mulVec_eq_zero_of_exp_zero_on_Ioo ht hB_zero
    have hexp_v : NormedSpace.exp ((t / 2) • Aᵀ) *ᵥ v = 0 := hobs _ hpow
    have hinv : NormedSpace.exp (-((t / 2) • Aᵀ)) * NormedSpace.exp ((t / 2) • Aᵀ) = 1 := by
      open scoped Matrix.Norms.L2Operator in
      rw [← Matrix.exp_add_of_commute _ _
        (((Commute.refl Aᵀ).smul_left (t / 2)).neg_left.smul_right (t / 2)),
        neg_add_cancel, NormedSpace.exp_zero]
    calc v = (1 : Matrix n n ℝ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (NormedSpace.exp (-((t / 2) • Aᵀ)) * NormedSpace.exp ((t / 2) • Aᵀ)) *ᵥ v := by
            rw [hinv]
      _ = NormedSpace.exp (-((t / 2) • Aᵀ)) *ᵥ (NormedSpace.exp ((t / 2) • Aᵀ) *ᵥ v) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hexp_v, Matrix.mulVec_zero]

/-- If `(A, B)` is controllable (`A.IsControllable B`), then
`continuousControllabilityGramian A B t` is positive definite for every `t > 0`. -/
theorem IsControllable.posDef_continuousControllabilityGramian {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hctrl : A.IsControllable B) {t : ℝ} (ht : 0 < t) :
    (continuousControllabilityGramian A B t).PosDef :=
  (posDef_continuousControllabilityGramian_iff A B ht).mpr hctrl

/-- If `A.controllabilityRank B = Fintype.card n`, then `continuousControllabilityGramian A B t`
is positive definite for every `t > 0`. -/
theorem posDef_continuousControllabilityGramian_of_controllabilityRank_eq_card {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} (hrank : A.controllabilityRank B = Fintype.card n) {t : ℝ} (ht : 0 < t) :
    (continuousControllabilityGramian A B t).PosDef :=
  ((controllabilityRank_eq_card_iff_isControllable A B).mp
    hrank).posDef_continuousControllabilityGramian ht

/-- **Kalman controllability equivalence for the infinite-horizon continuous Gramian**: under
Hurwitz stability `hA`, `(infiniteControllabilityGramian A B).PosDef` if and only if `(A, B)` is
controllable. Holds unconditionally including on `IsEmpty n`. -/
theorem IsHurwitzStable.posDef_infiniteControllabilityGramian_iff {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) :
    (infiniteControllabilityGramian A B).PosDef ↔ A.IsControllable B := by
  constructor
  · intro hpd
    rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
    intro v hv
    have hq : v ⬝ᵥ (infiniteControllabilityGramian A B *ᵥ v) = 0 := by
      rw [hA.dotProduct_infiniteControllabilityGramian_mulVec]
      have hfun : (fun s : ℝ ↦
          (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v)) ⬝ᵥ
            (Bᵀ *ᵥ (NormedSpace.exp (s • Aᵀ) *ᵥ v))) = fun _ ↦ 0 := by
        funext s
        rw [exp_mulVec_eq_zero_of_unobservable hv s, dotProduct_zero]
      rw [hfun]
      simp
    exact (hpd.posSemidef.dotProduct_mulVec_zero_iff (x := v)).mp (by simpa [star_trivial] using hq)
      |> fun hM ↦ hpd.mulVec_injective (by simpa using hM)
  · intro hctrl
    have hpd1 : (continuousControllabilityGramian A B 1).PosDef :=
      hctrl.posDef_continuousControllabilityGramian zero_lt_one
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (by simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]) fun v hv ↦ ?_
    have h1 : 0 < v ⬝ᵥ continuousControllabilityGramian A B 1 *ᵥ v := by
      simpa [star_trivial] using hpd1.dotProduct_mulVec_pos hv
    have hsub : 0 ≤ v ⬝ᵥ
        (infiniteControllabilityGramian A B - continuousControllabilityGramian A B 1) *ᵥ v := by
      simpa [star_trivial] using
        (hA.posSemidef_infiniteControllabilityGramian_sub B 1).dotProduct_mulVec_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, sub_nonneg] at hsub
    simpa [star_trivial] using lt_of_lt_of_le h1 hsub

/-- If `A` is Hurwitz stable and `(A, B)` is controllable, then
`infiniteControllabilityGramian A B` is positive definite. -/
theorem IsHurwitzStable.posDef_infiniteControllabilityGramian {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) {B : Matrix n m ℝ} (hctrl : A.IsControllable B) :
    (infiniteControllabilityGramian A B).PosDef :=
  (hA.posDef_infiniteControllabilityGramian_iff B).mpr hctrl

/-- If `A` is Hurwitz stable and `A.controllabilityRank B = Fintype.card n`, then
`infiniteControllabilityGramian A B` is positive definite. -/
theorem IsHurwitzStable.posDef_infiniteControllabilityGramian_of_rank_eq
    {A : Matrix n n ℝ} (hA : A.IsHurwitzStable) {B : Matrix n m ℝ}
    (hrank : A.controllabilityRank B = Fintype.card n) :
    (infiniteControllabilityGramian A B).PosDef :=
  hA.posDef_infiniteControllabilityGramian
    ((controllabilityRank_eq_card_iff_isControllable A B).mp hrank)

end KalmanPosDef

/-! ### 5. Ornstein–Uhlenbeck Transient Covariance and Weak Gaussian Convergence -/

section OrnsteinUhlenbeck

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m]

/-- Symmetry of `Matrix.ouCovariance` when the initial covariance `S₀` is symmetric. -/
theorem isSymm_ouCovariance (A : Matrix n n ℝ) (B : Matrix n m ℝ) {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.IsSymm) (t : ℝ) :
    (ouCovariance A B S₀ t).IsSymm := by
  rw [IsSymm, ouCovariance_def, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
    ← Matrix.exp_transpose, ← Matrix.exp_transpose, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_transpose, hS₀.eq, Matrix.mul_assoc,
    transpose_continuousControllabilityGramian]

/-- Positive semidefiniteness of `Matrix.ouCovariance` for `0 ≤ t` whenever `S₀.PosSemidef`. -/
theorem posSemidef_ouCovariance (A : Matrix n n ℝ) (B : Matrix n m ℝ) {S₀ : Matrix n n ℝ}
    (hS₀ : S₀.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (ouCovariance A B S₀ t).PosSemidef := by
  rw [ouCovariance_def]
  have h1 : (NormedSpace.exp (t • A) * S₀ * NormedSpace.exp (t • Aᵀ)).PosSemidef := by
    have hconj : NormedSpace.exp (t • Aᵀ) = (NormedSpace.exp (t • A))ᴴ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.exp_transpose,
        Matrix.transpose_smul]
    rw [hconj]
    exact hS₀.mul_mul_conjTranspose_same (NormedSpace.exp (t • A))
  exact h1.add (posSemidef_continuousControllabilityGramian A B ht)

/-- Under Hurwitz stability, `Matrix.ouCovariance A B S₀ t` converges to
`infiniteControllabilityGramian A B` as `t → +∞`. -/
theorem IsHurwitzStable.tendsto_ouCovariance {A : Matrix n n ℝ} (hA : A.IsHurwitzStable)
    (B : Matrix n m ℝ) (S₀ : Matrix n n ℝ) :
    Tendsto (ouCovariance A B S₀) atTop (𝓝 (infiniteControllabilityGramian A B)) := by
  have h1 := hA.tendsto_exp_smul_atTop_zero
  have h2 := hA.transpose.tendsto_exp_smul_atTop_zero
  have htrans :
      Tendsto (fun t : ℝ ↦ NormedSpace.exp (t • A) * S₀ * NormedSpace.exp (t • Aᵀ))
        atTop (𝓝 0) := by
    simpa [Matrix.zero_mul, Matrix.mul_zero] using (h1.mul tendsto_const_nhds).mul h2
  have hsum := htrans.add (hA.tendsto_continuousControllabilityGramian B)
  rw [zero_add] at hsum
  exact hsum.congr (fun _ ↦ rfl)

private lemma tendsto_multivariateGaussian_of_tendsto
    {m_vec : ℝ → EuclideanSpace ℝ n} {S : ℝ → Matrix n n ℝ} {m₀ : EuclideanSpace ℝ n}
    {S₀ : Matrix n n ℝ} (hm : Tendsto m_vec atTop (𝓝 m₀)) (hS : Tendsto S atTop (𝓝 S₀))
    (hS_psd : ∀ᶠ t in atTop, (S t).PosSemidef) (hS₀_psd : S₀.PosSemidef) :
    Tendsto (fun t ↦ (ProbabilityTheory.multivariateGaussian (m_vec t) (S t)).toProbabilityMeasure)
      atTop (𝓝 (ProbabilityTheory.multivariateGaussian m₀ S₀).toProbabilityMeasure) := by
  classical
  let S_sub : ℝ → {M : Matrix n n ℝ // M.PosSemidef} := fun t ↦
    if ht : (S t).PosSemidef then ⟨S t, ht⟩ else ⟨S₀, hS₀_psd⟩
  have hcov_val : Tendsto (fun t ↦ (S_sub t).val) atTop (𝓝 S₀) :=
    hS.congr' <| by
      filter_upwards [hS_psd] with t ht
      dsimp only [S_sub]
      split_ifs
      rfl
  have hcov : Tendsto S_sub atTop (𝓝 ⟨S₀, hS₀_psd⟩) := tendsto_subtype_rng.mpr hcov_val
  have hlim :
      Tendsto
        (fun t ↦
          (ProbabilityTheory.multivariateGaussian (m_vec t) (S_sub t).val).toProbabilityMeasure)
        atTop (𝓝 (ProbabilityTheory.multivariateGaussian m₀ S₀).toProbabilityMeasure) := by
    simpa only [Function.comp_def] using
      ((TauCeti.Probability.continuous_multivariateGaussian (ι := n)).tendsto
        (m₀, ⟨S₀, hS₀_psd⟩)).comp (hm.prodMk_nhds hcov)
  refine hlim.congr' ?_
  filter_upwards [hS_psd] with t ht
  dsimp only [S_sub]
  split_ifs
  rfl

/-- **Weak convergence of Ornstein–Uhlenbeck transient Gaussian distributions**: for Hurwitz-stable
`A`, any initial mean `m₀`, and any positive-semidefinite initial covariance `S₀`,
`N(exp (t • A) m₀, ouCovariance A B S₀ t)` converges weakly to
`N(0, infiniteControllabilityGramian A B)` as `t → +∞`. -/
theorem IsHurwitzStable.tendsto_multivariateGaussian_ouCovariance {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) {S₀ : Matrix n n ℝ} (hS₀ : S₀.PosSemidef)
    (m₀ : EuclideanSpace ℝ n) :
    Tendsto
      (fun t : ℝ ↦
        (ProbabilityTheory.multivariateGaussian
          ((NormedSpace.exp (t • A)).toEuclideanLin m₀)
          (ouCovariance A B S₀ t)).toProbabilityMeasure)
      atTop
      (𝓝 (ProbabilityTheory.multivariateGaussian 0
        (infiniteControllabilityGramian A B)).toProbabilityMeasure) := by
  have hmean :
      Tendsto (fun t : ℝ ↦ (NormedSpace.exp (t • A)).toEuclideanLin m₀) atTop (𝓝 0) := by
    have hcont : Continuous fun M : Matrix n n ℝ ↦ M.toEuclideanLin m₀ := by
      have hmul : Continuous fun M : Matrix n n ℝ ↦ WithLp.toLp 2 (M *ᵥ m₀.ofLp) :=
        (PiLp.continuous_toLp 2 (fun _ : n ↦ ℝ)).comp
          ((continuous_id : Continuous fun M : Matrix n n ℝ ↦ M).matrix_mulVec continuous_const)
      exact hmul.congr fun M ↦ rfl
    have h0 := hcont.continuousAt.tendsto.comp hA.tendsto_exp_smul_atTop_zero
    simp only [Function.comp_def, map_zero, LinearMap.zero_apply] at h0
    exact h0
  exact tendsto_multivariateGaussian_of_tendsto hmean (hA.tendsto_ouCovariance B S₀)
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ posSemidef_ouCovariance A B hS₀ ht)
    (posSemidef_infiniteControllabilityGramian A B)

end OrnsteinUhlenbeck

/-! ### 6. Nontrivial `Fin 2` Controllable and Uncontrollable Hurwitz Witnesses -/

section FinTwoWitnesses

/-- Controllable damped `Fin 2` Hurwitz drift matrix `[[-1, 1], [0, -1]]`. -/
def hurwitzControllableAFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => 0 | 1, 1 => -1

/-- Uncontrollable damped `Fin 2` Hurwitz drift matrix `[[-1, 0], [0, -1]]`. -/
def hurwitzUncontrollableAFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => -1 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => -1

/-- Single-input `Fin 2` control matrix `[[0], [√2]]`. -/
def hurwitzWitnessBFinTwo : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun | 0, 0 => 0 | 1, 0 => Real.sqrt 2

/-- Exact infinite-horizon controllability Gramian `[[1/2, 1/2], [1/2, 1]]` for
`(hurwitzControllableAFinTwo, hurwitzWitnessBFinTwo)`. -/
def hurwitzControllableGramianFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 / 2 | 0, 1 => 1 / 2 | 1, 0 => 1 / 2 | 1, 1 => 1

/-- Exact infinite-horizon controllability Gramian `[[0, 0], [0, 1]]` for
`(hurwitzUncontrollableAFinTwo, hurwitzWitnessBFinTwo)`. -/
def hurwitzUncontrollableGramianFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => 1

/-- `hurwitzControllableAFinTwo` is Hurwitz stable. -/
theorem isHurwitzStable_hurwitzControllableAFinTwo :
    hurwitzControllableAFinTwo.IsHurwitzStable := by
  rw [isHurwitzStable_fin_two_iff]
  constructor
  · simp [hurwitzControllableAFinTwo, Matrix.trace, Fin.sum_univ_two]
  · simp [hurwitzControllableAFinTwo, Matrix.det_fin_two]

/-- `(hurwitzControllableAFinTwo, hurwitzWitnessBFinTwo)` is Kalman controllable. -/
theorem isControllable_hurwitzControllableAFinTwo :
    hurwitzControllableAFinTwo.IsControllable hurwitzWitnessBFinTwo := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  have h0 := congrFun (hv 0) 0
  have h1 := congrFun (hv 1) 0
  rw [pow_zero, Matrix.mul_one] at h0
  rw [pow_one] at h1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.transpose_apply, hurwitzControllableAFinTwo, hurwitzWitnessBFinTwo, Matrix.of_apply,
    zero_mul, zero_add, Pi.zero_apply] at h0 h1
  have hsqrt : Real.sqrt 2 ≠ 0 := by positivity
  have hv1 : v 1 = 0 := (mul_eq_zero.mp h0).resolve_left hsqrt
  have hv0 : v 0 = 0 := by
    rw [hv1] at h1
    have h1' : Real.sqrt 2 * v 0 = 0 := by linarith
    exact (mul_eq_zero.mp h1').resolve_left hsqrt
  ext i
  fin_cases i <;> assumption

/-- Exact computation of `infiniteControllabilityGramian` for the controllable `Fin 2` witness. -/
theorem infiniteControllabilityGramian_hurwitzControllable_eq :
    infiniteControllabilityGramian hurwitzControllableAFinTwo hurwitzWitnessBFinTwo =
      hurwitzControllableGramianFinTwo := by
  symm
  refine isHurwitzStable_hurwitzControllableAFinTwo
    |>.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hurwitzControllableAFinTwo, hurwitzWitnessBFinTwo, hurwitzControllableGramianFinTwo,
      Matrix.mul_apply, Fin.sum_univ_two] <;>
    norm_num

/-- `infiniteControllabilityGramian hurwitzControllableAFinTwo hurwitzWitnessBFinTwo` is positive
definite. -/
theorem posDef_infiniteControllabilityGramian_hurwitzControllable :
    (infiniteControllabilityGramian hurwitzControllableAFinTwo hurwitzWitnessBFinTwo).PosDef :=
  isHurwitzStable_hurwitzControllableAFinTwo.posDef_infiniteControllabilityGramian
    isControllable_hurwitzControllableAFinTwo

/-- `hurwitzUncontrollableAFinTwo` is Hurwitz stable. -/
theorem isHurwitzStable_hurwitzUncontrollableAFinTwo :
    hurwitzUncontrollableAFinTwo.IsHurwitzStable := by
  have hneg : hurwitzUncontrollableAFinTwo = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hurwitzUncontrollableAFinTwo]
  rw [hneg]
  exact isHurwitzStable_neg_one

/-- `(hurwitzUncontrollableAFinTwo, hurwitzWitnessBFinTwo)` is not controllable. -/
theorem not_isControllable_hurwitzUncontrollableAFinTwo :
    ¬ hurwitzUncontrollableAFinTwo.IsControllable hurwitzWitnessBFinTwo := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro h
  have hneg : hurwitzUncontrollableAFinTwo = (-1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hurwitzUncontrollableAFinTwo]
  let e₀ : Fin 2 → ℝ := Pi.single 0 1
  have he₀ : e₀ = 0 := h e₀ fun k ↦ by
    ext j
    fin_cases j
    rw [hneg, Matrix.transpose_neg, Matrix.transpose_one]
    have hpow : ((-1 : Matrix (Fin 2) (Fin 2) ℝ) ^ k) =
        ((-1 : ℝ) ^ k) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [show (-1 : Matrix (Fin 2) (Fin 2) ℝ) = (-1 : ℝ) • 1 from by simp, smul_pow, one_pow]
    rw [hpow, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mulVec]
    simp [e₀, hurwitzWitnessBFinTwo]
  exact (one_ne_zero (α := ℝ)) (by simpa [e₀] using congrFun he₀ 0)

/-- Exact computation of `infiniteControllabilityGramian` for the uncontrollable `Fin 2` witness. -/
theorem infiniteControllabilityGramian_hurwitzUncontrollable_eq :
    infiniteControllabilityGramian hurwitzUncontrollableAFinTwo hurwitzWitnessBFinTwo =
      hurwitzUncontrollableGramianFinTwo := by
  symm
  refine isHurwitzStable_hurwitzUncontrollableAFinTwo
    |>.eq_infiniteControllabilityGramian_of_mul_add_mul_transpose_eq ?_
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hurwitzUncontrollableAFinTwo, hurwitzWitnessBFinTwo, hurwitzUncontrollableGramianFinTwo,
      Matrix.mul_apply, Fin.sum_univ_two]; norm_num

/-- `infiniteControllabilityGramian hurwitzUncontrollableAFinTwo hurwitzWitnessBFinTwo` is not
positive definite. -/
theorem not_posDef_infiniteControllabilityGramian_hurwitzUncontrollable :
    ¬ (infiniteControllabilityGramian hurwitzUncontrollableAFinTwo hurwitzWitnessBFinTwo).PosDef :=
  fun hpd ↦ not_isControllable_hurwitzUncontrollableAFinTwo
    ((isHurwitzStable_hurwitzUncontrollableAFinTwo.posDef_infiniteControllabilityGramian_iff
      hurwitzWitnessBFinTwo).mp hpd)

end FinTwoWitnesses

end Matrix
