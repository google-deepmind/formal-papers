/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.StdBasis
public import TauCeti.Geometry.Symplectic.Hamiltonian.GeodesicFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.Integrable

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Symplectic.Hamiltonian.Manifold.Naturality
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.Topology.Algebra.Module.BilinearForm

/-!
# Dynamical Noether Symmetries, Quadratic Killing Tensors, and Clairaut Reductions

Time-dependent Euler–Lagrange equations and the dynamical Noether theorem for velocity-dependent
transformations on a real normed space `E`, natural mechanical Lagrangians `T - V` with quadratic
Killing tensors and potential compatibility pairs, coordinate-chart expansions on `Fin n → ℝ`,
Poisson-commutation on the cotangent phase space `E × StrongDual ℝ E`, the Clairaut–Legendre
envelope identity, energy conservation as the metric base case, and a harmonic-oscillator
sharpness counterexample for the potential compatibility factor of `2`.

## Main declarations

* `Variational.IsTimeDepEulerLagrange`, `Variational.noetherCharge`,
  `Variational.noetherProlongation`, `Variational.hasDerivAt_noetherCharge_of_eulerLagrange`,
  `Variational.IsNoetherSymmetryAlong`, `Variational.noetherCharge_eq_of_isNoetherSymmetry`:
  general time-dependent Euler–Lagrange equation and dynamical Noether conservation law.
* `Variational.naturalLagrangian`, `Variational.eulerLagrange_naturalLagrangian_iff`,
  `Variational.covDerivBilin`, `Variational.quadraticKillingResidual`,
  `Variational.IsQuadraticKillingTensorOn`, `Variational.covDerivBilin_cyclic_eq_zero_iff`,
  `Variational.isQuadraticKillingTensorOn_iff_cyclic`, `Variational.IsKillingPotentialPairOn`,
  `Variational.quadraticCharge`, `Variational.hasDerivAt_quadraticCharge_of_eulerLagrange`,
  `Variational.quadraticCharge_eq_of_killing`: natural mechanical systems, covariant derivatives of
  bilinear forms, quadratic Killing tensors, and quadratic conserved charges.
* `Variational.covDerivBilin_basis_eq_sum_fin`, `Variational.quadraticKillingResidual_eq_sum_fin`,
  `Variational.isKillingPotentialPairOn_eq_sum_fin`,
  `Variational.isKillingPotentialPairOn_iff_fin`: coordinate-chart expansions on `Fin n → ℝ`.
* `Variational.naturalHamiltonian`, `Variational.quadraticPhaseCharge`,
  `Variational.legendreHamiltonian_naturalLagrangian`,
  `Variational.hamiltonianVectorField_naturalHamiltonian`,
  `Variational.poissonBracket_naturalHamiltonian_quadraticPhaseCharge`,
  `Variational.poissonBracket_naturalHamiltonian_quadraticPhaseCharge_eq_zero`,
  `Variational.isFirstIntegral_naturalHamiltonian_quadraticPhaseCharge`: cotangent Hamiltonian and
  Poisson-bracket conservation.
* `Variational.clairaut_legendre_solve`: Clairaut–Legendre envelope relation.
* `Variational.isQuadraticKillingTensorOn_metric`, `Variational.isKillingPotentialPairOn_metric`,
  `Variational.quadraticCharge_energy_conservation`,
  `Variational.harmonic_oscillator_factor_two_sharpness`: energy conservation base case and
  factor-of-two sharpness witness.

## References

* Andronikos Paliathanasis, *New cosmological solutions in hybrid metric-Palatini gravity from
  dynamical symmetries*, arXiv:2011.05615 (2020) (source licensed under CC BY 4.0).
-/

public section

namespace Variational

open ContinuousLinearMap Filter Function Set TauCeti TauCeti.Manifold
open scoped Topology

section DynamicalNoether

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-dependent Euler–Lagrange equation along `(q, v)` for `L : ℝ × E × E → ℝ` at time `t`:
`q'(t) = v(t)` and `d/dt (∂_v L(t, q(t), v(t))) = ∂_q L(t, q(t), v(t))`. -/
def IsTimeDepEulerLagrange (L : ℝ × E × E → ℝ) (q v : ℝ → E) (t : ℝ) : Prop :=
  HasDerivAt q (v t) t ∧
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (s, q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L (t, y, v t)) (q t)) t

/-- Definitional unfolding of `IsTimeDepEulerLagrange`. -/
theorem isTimeDepEulerLagrange_def (L : ℝ × E × E → ℝ) (q v : ℝ → E) (t : ℝ) :
    IsTimeDepEulerLagrange L q v t =
      (HasDerivAt q (v t) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (s, q s, u)) (v s))
          (fderiv ℝ (fun y ↦ L (t, y, v t)) (q t)) t) := by
  rfl

/-- Characterization of the time-dependent Euler–Lagrange equation. -/
@[simp]
theorem isTimeDepEulerLagrange_iff (L : ℝ × E × E → ℝ) (q v : ℝ → E) (t : ℝ) :
    IsTimeDepEulerLagrange L q v t ↔
      HasDerivAt q (v t) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (s, q s, u)) (v s))
          (fderiv ℝ (fun y ↦ L (t, y, v t)) (q t)) t := by
  rfl

/-- Specialization of `IsTimeDepEulerLagrange` to a time-independent Lagrangian `L₀ : E × E → ℝ`. -/
theorem isTimeDepEulerLagrange_autonomous_iff (L₀ : E × E → ℝ) (q v : ℝ → E) (t : ℝ) :
    IsTimeDepEulerLagrange (fun x : ℝ × E × E ↦ L₀ x.2) q v t ↔
      HasDerivAt q (v t) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L₀ (q s, u)) (v s))
          (fderiv ℝ (fun y ↦ L₀ (y, v t)) (q t)) t := by
  rfl

/-- The dynamical Noether charge `ξ (∂_v L(v) - L) - ∂_v L(η) + f` associated to a
time-dependent Lagrangian `L` and infinitesimal generator `(ξ, η)` with gauge potential `f`. -/
noncomputable def noetherCharge (L : ℝ × E × E → ℝ) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (f : ℝ × E × E → ℝ) (t : ℝ) (q v : E) : ℝ :=
  ξ (t, q, v) * (fderiv ℝ (fun u ↦ L (t, q, u)) v v - L (t, q, v)) -
    fderiv ℝ (fun u ↦ L (t, q, u)) v (η (t, q, v)) + f (t, q, v)

/-- Definitional unfolding of `noetherCharge`. -/
theorem noetherCharge_def (L : ℝ × E × E → ℝ) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (f : ℝ × E × E → ℝ) (t : ℝ) (q v : E) :
    noetherCharge L ξ η f t q v =
      ξ (t, q, v) * (fderiv ℝ (fun u ↦ L (t, q, u)) v v - L (t, q, v)) -
        fderiv ℝ (fun u ↦ L (t, q, u)) v (η (t, q, v)) + f (t, q, v) := by
  rfl

/-- Pointwise evaluation formula for the dynamical Noether charge. -/
@[simp]
theorem noetherCharge_apply (L : ℝ × E × E → ℝ) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (f : ℝ × E × E → ℝ) (t : ℝ) (q v : E) :
    noetherCharge L ξ η f t q v =
      ξ (t, q, v) * (fderiv ℝ (fun u ↦ L (t, q, u)) v v - L (t, q, v)) -
        fderiv ℝ (fun u ↦ L (t, q, u)) v (η (t, q, v)) + f (t, q, v) := by
  rfl

/-- For an autonomous Lagrangian `L₀ : E × E → ℝ`, the Noether charge reduces to the autonomous
formula. -/
theorem noetherCharge_autonomous (L₀ : E × E → ℝ) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (f : ℝ × E × E → ℝ) (t : ℝ) (q v : E) :
    noetherCharge (fun x : ℝ × E × E ↦ L₀ x.2) ξ η f t q v =
      ξ (t, q, v) * (fderiv ℝ (fun u ↦ L₀ (q, u)) v v - L₀ (q, v)) -
        fderiv ℝ (fun u ↦ L₀ (q, u)) v (η (t, q, v)) + f (t, q, v) := by
  rfl

/-- Time translation `(ξ, η, f) = (1, 0, 0)` yields the Lagrangian energy `∂_v L(v) - L`. -/
theorem noetherCharge_timeTranslation (L : ℝ × E × E → ℝ) (t : ℝ) (q v : E) :
    noetherCharge L (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) t q v =
      fderiv ℝ (fun u ↦ L (t, q, u)) v v - L (t, q, v) := by
  simp

/-- The first-order dynamical Noether prolongation of `(ξ, η)` with total derivatives `(ξ', η')`
acting on `L`: `∂_t L · ξ + ∂_q L(η) + ∂_v L(η' - ξ' • v) + ξ' · L`. -/
noncomputable def noetherProlongation (L : ℝ × E × E → ℝ) (ξ : ℝ × E × E → ℝ)
    (η : ℝ × E × E → E) (t : ℝ) (q v : E) (ξ' : ℝ) (η' : E) : ℝ :=
  deriv (fun s ↦ L (s, q, v)) t * ξ (t, q, v) +
    fderiv ℝ (fun y ↦ L (t, y, v)) q (η (t, q, v)) +
    fderiv ℝ (fun u ↦ L (t, q, u)) v (η' - ξ' • v) +
    ξ' * L (t, q, v)

/-- Definitional unfolding of `noetherProlongation`. -/
theorem noetherProlongation_def (L : ℝ × E × E → ℝ) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (t : ℝ) (q v : E) (ξ' : ℝ) (η' : E) :
    noetherProlongation L ξ η t q v ξ' η' =
      deriv (fun s ↦ L (s, q, v)) t * ξ (t, q, v) +
        fderiv ℝ (fun y ↦ L (t, y, v)) q (η (t, q, v)) +
        fderiv ℝ (fun u ↦ L (t, q, u)) v (η' - ξ' • v) +
        ξ' * L (t, q, v) := by
  rfl

/-- Pointwise evaluation formula for `noetherProlongation`. -/
@[simp]
theorem noetherProlongation_apply (L : ℝ × E × E → ℝ) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (t : ℝ) (q v : E) (ξ' : ℝ) (η' : E) :
    noetherProlongation L ξ η t q v ξ' η' =
      deriv (fun s ↦ L (s, q, v)) t * ξ (t, q, v) +
        fderiv ℝ (fun y ↦ L (t, y, v)) q (η (t, q, v)) +
        fderiv ℝ (fun u ↦ L (t, q, u)) v (η' - ξ' • v) +
        ξ' * L (t, q, v) := by
  rfl

/-- For an autonomous Lagrangian `L₀ : E × E → ℝ`, the explicit time-derivative term in
`noetherProlongation` vanishes. -/
theorem noetherProlongation_autonomous (L₀ : E × E → ℝ) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (t : ℝ) (q v : E) (ξ' : ℝ) (η' : E) :
    noetherProlongation (fun x : ℝ × E × E ↦ L₀ x.2) ξ η t q v ξ' η' =
      fderiv ℝ (fun y ↦ L₀ (y, v)) q (η (t, q, v)) +
        fderiv ℝ (fun u ↦ L₀ (q, u)) v (η' - ξ' • v) +
        ξ' * L₀ (q, v) := by
  simp [noetherProlongation_apply]

private lemma deriv_slice_time_eq {L : ℝ × E × E → ℝ} {t : ℝ} {q v : E}
    (hL : DifferentiableAt ℝ L (t, q, v)) :
    deriv (fun s ↦ L (s, q, v)) t = fderiv ℝ L (t, q, v) (1, 0, 0) := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, q, v)) (1, (0, 0)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (q, v))
  exact (hL.hasFDerivAt.comp_hasDerivAt t hpath).deriv

private lemma fderiv_slice_pos_apply {L : ℝ × E × E → ℝ} {t : ℝ} {q v : E}
    (hL : DifferentiableAt ℝ L (t, q, v)) (δq : E) :
    fderiv ℝ (fun y ↦ L (t, y, v)) q δq = fderiv ℝ L (t, q, v) (0, δq, 0) := by
  have hp : DifferentiableAt ℝ (fun p : E × E ↦ L (t, p)) (q, v) :=
    hL.comp (q, v) (hasFDerivAt_prodMk_right t (q, v)).differentiableAt
  rw [fderiv_slice_left hp, fderiv_slice_right hL]
  simp

private lemma fderiv_slice_vel_apply {L : ℝ × E × E → ℝ} {t : ℝ} {q v : E}
    (hL : DifferentiableAt ℝ L (t, q, v)) (δv : E) :
    fderiv ℝ (fun u ↦ L (t, q, u)) v δv = fderiv ℝ L (t, q, v) (0, 0, δv) := by
  have hp : DifferentiableAt ℝ (fun p : E × E ↦ L (t, p)) (q, v) :=
    hL.comp (q, v) (hasFDerivAt_prodMk_right t (q, v)).differentiableAt
  rw [fderiv_slice_right hp, fderiv_slice_right hL]
  simp

/-- **Dynamical Noether derivative identity.** Along an Euler–Lagrange curve `(q, v)` for `L`,
the time derivative of `noetherCharge L ξ η f s (q s) (v s)` equals `f' - noetherProlongation`,
where `ξ'`, `η'`, and `f'` are the total time derivatives of `ξ`, `η`, and `f` along the
curve. -/
theorem hasDerivAt_noetherCharge_of_eulerLagrange {L : ℝ × E × E → ℝ} {ξ : ℝ × E × E → ℝ}
    {η : ℝ × E × E → E} {f : ℝ × E × E → ℝ} {q v : ℝ → E} {t ξ' f' : ℝ} {η' : E}
    (hEL : IsTimeDepEulerLagrange L q v t) (hL : DifferentiableAt ℝ L (t, q t, v t))
    (hv : DifferentiableAt ℝ v t)
    (hξ : HasDerivAt (fun s ↦ ξ (s, q s, v s)) ξ' t)
    (hη : HasDerivAt (fun s ↦ η (s, q s, v s)) η' t)
    (hf : HasDerivAt (fun s ↦ f (s, q s, v s)) f' t) :
    HasDerivAt (fun s ↦ noetherCharge L ξ η f s (q s) (v s))
      (f' - noetherProlongation L ξ η t (q t) (v t) ξ' η') t := by
  obtain ⟨hq, hp⟩ := hEL
  have hLc : HasDerivAt (fun s ↦ L (s, q s, v s))
      (fderiv ℝ L (t, q t, v t) (1, v t, deriv v t)) t :=
    hL.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hq.prodMk hv.hasDerivAt))
  have hE : HasDerivAt
      (fun s ↦ fderiv ℝ (fun u ↦ L (s, q s, u)) (v s) (v s) - L (s, q s, v s))
      (-deriv (fun s ↦ L (s, q t, v t)) t) t := by
    refine ((hp.clm_apply hv.hasDerivAt).sub hLc).congr_deriv ?_
    have hsplit : fderiv ℝ L (t, q t, v t) (1, v t, deriv v t) =
        fderiv ℝ L (t, q t, v t) (1, 0, 0) + fderiv ℝ L (t, q t, v t) (0, v t, 0) +
          fderiv ℝ L (t, q t, v t) (0, 0, deriv v t) := by
      rw [← map_add, ← map_add]
      congr 1
      ext <;> simp
    rw [hsplit, ← deriv_slice_time_eq hL, ← fderiv_slice_pos_apply hL,
      ← fderiv_slice_vel_apply hL]
    ring
  have h1 := hξ.mul hE
  have h2 := hp.clm_apply hη
  refine ((h1.sub h2).add hf).congr_deriv ?_
  simp only [noetherProlongation_apply, map_sub, map_smul, smul_eq_mul]
  ring

/-- A generator `(ξ, η, f)` is a **dynamical Noether symmetry** along `(q, v)` on `s : Set ℝ`
when `ξ`, `η`, `f` are differentiable along the curve on `s` and the prolongation condition
`noetherProlongation = d/dt f` holds on `s`. -/
def IsNoetherSymmetryAlong (L : ℝ × E × E → ℝ) (ξ : ℝ × E × E → ℝ) (η : ℝ × E × E → E)
    (f : ℝ × E × E → ℝ) (q v : ℝ → E) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    DifferentiableAt ℝ (fun r ↦ ξ (r, q r, v r)) t ∧
      DifferentiableAt ℝ (fun r ↦ η (r, q r, v r)) t ∧
      DifferentiableAt ℝ (fun r ↦ f (r, q r, v r)) t ∧
      noetherProlongation L ξ η t (q t) (v t)
        (deriv (fun r ↦ ξ (r, q r, v r)) t)
        (deriv (fun r ↦ η (r, q r, v r)) t) =
        deriv (fun r ↦ f (r, q r, v r)) t

/-- Definitional unfolding of `IsNoetherSymmetryAlong`. -/
theorem isNoetherSymmetryAlong_def (L : ℝ × E × E → ℝ) (ξ : ℝ × E × E → ℝ)
    (η : ℝ × E × E → E) (f : ℝ × E × E → ℝ) (q v : ℝ → E) (s : Set ℝ) :
    IsNoetherSymmetryAlong L ξ η f q v s =
      (∀ t ∈ s,
        DifferentiableAt ℝ (fun r ↦ ξ (r, q r, v r)) t ∧
          DifferentiableAt ℝ (fun r ↦ η (r, q r, v r)) t ∧
          DifferentiableAt ℝ (fun r ↦ f (r, q r, v r)) t ∧
          noetherProlongation L ξ η t (q t) (v t)
            (deriv (fun r ↦ ξ (r, q r, v r)) t)
            (deriv (fun r ↦ η (r, q r, v r)) t) =
            deriv (fun r ↦ f (r, q r, v r)) t) := by
  rfl

/-- Characterization of `IsNoetherSymmetryAlong`. -/
@[simp]
theorem isNoetherSymmetryAlong_iff (L : ℝ × E × E → ℝ) (ξ : ℝ × E × E → ℝ)
    (η : ℝ × E × E → E) (f : ℝ × E × E → ℝ) (q v : ℝ → E) (s : Set ℝ) :
    IsNoetherSymmetryAlong L ξ η f q v s ↔
      ∀ t ∈ s,
        DifferentiableAt ℝ (fun r ↦ ξ (r, q r, v r)) t ∧
          DifferentiableAt ℝ (fun r ↦ η (r, q r, v r)) t ∧
          DifferentiableAt ℝ (fun r ↦ f (r, q r, v r)) t ∧
          noetherProlongation L ξ η t (q t) (v t)
            (deriv (fun r ↦ ξ (r, q r, v r)) t)
            (deriv (fun r ↦ η (r, q r, v r)) t) =
            deriv (fun r ↦ f (r, q r, v r)) t := by
  rfl

/-- Construct `IsNoetherSymmetryAlong` from explicit curve derivatives `ξ'`, `η'`, `f'`. -/
theorem isNoetherSymmetryAlong_of_hasDerivAt {L : ℝ × E × E → ℝ} {ξ : ℝ × E × E → ℝ}
    {η : ℝ × E × E → E} {f : ℝ × E × E → ℝ} {q v : ℝ → E} {s : Set ℝ}
    {ξ' f' : ℝ → ℝ} {η' : ℝ → E}
    (hξ : ∀ t ∈ s, HasDerivAt (fun r ↦ ξ (r, q r, v r)) (ξ' t) t)
    (hη : ∀ t ∈ s, HasDerivAt (fun r ↦ η (r, q r, v r)) (η' t) t)
    (hf : ∀ t ∈ s, HasDerivAt (fun r ↦ f (r, q r, v r)) (f' t) t)
    (hprol : ∀ t ∈ s, noetherProlongation L ξ η t (q t) (v t) (ξ' t) (η' t) = f' t) :
    IsNoetherSymmetryAlong L ξ η f q v s := fun t ht ↦ by
  refine ⟨(hξ t ht).differentiableAt, (hη t ht).differentiableAt, (hf t ht).differentiableAt, ?_⟩
  rw [(hξ t ht).deriv, (hη t ht).deriv, (hf t ht).deriv]
  exact hprol t ht

/-- **Dynamical Noether conservation theorem.** On any preconnected set `s : Set ℝ`, if `(q, v)`
solves the time-dependent Euler–Lagrange equations of `L` and `(ξ, η, f)` is a dynamical Noether
symmetry along `(q, v)` on `s`, then `noetherCharge L ξ η f` is constant on `s`. -/
theorem noetherCharge_eq_of_isNoetherSymmetry {L : ℝ × E × E → ℝ} {ξ : ℝ × E × E → ℝ}
    {η : ℝ × E × E → E} {f : ℝ × E × E → ℝ} {q v : ℝ → E} {s : Set ℝ}
    (hs : IsPreconnected s) (hEL : ∀ t ∈ s, IsTimeDepEulerLagrange L q v t)
    (hL : ∀ t ∈ s, DifferentiableAt ℝ L (t, q t, v t))
    (hv : ∀ t ∈ s, DifferentiableAt ℝ v t) (hsym : IsNoetherSymmetryAlong L ξ η f q v s)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    noetherCharge L ξ η f t (q t) (v t) = noetherCharge L ξ η f t₀ (q t₀) (v t₀) := by
  have hd : ∀ r ∈ s, HasDerivWithinAt (fun u ↦ noetherCharge L ξ η f u (q u) (v u)) 0 s r := by
    intro r hr
    rcases hsym r hr with ⟨hξr, hηr, hfr, hprol⟩
    have hdr := hasDerivAt_noetherCharge_of_eulerLagrange (hEL r hr) (hL r hr) (hv r hr)
      hξr.hasDerivAt hηr.hasDerivAt hfr.hasDerivAt
    rw [sub_eq_zero.mpr hprol.symm] at hdr
    exact hdr.hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ noetherCharge L ξ η f u (q u) (v u)) (f' := fun _ ↦ 0) (C := 0) hd
    (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht
  simpa [sub_eq_zero] using h

end DynamicalNoether

section NaturalLagrangian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **natural mechanical Lagrangian** `L(q, v) = g_q(v, v) / 2 - V(q)` on `E × E`, built
from `TauCeti.kineticLagrangian g` minus the potential energy `V`. -/
noncomputable def naturalLagrangian (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ) (x : E × E) : ℝ :=
  TauCeti.kineticLagrangian g x - V x.1

/-- Definitional unfolding of `naturalLagrangian`. -/
theorem naturalLagrangian_def (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ) :
    naturalLagrangian g V = fun x ↦ TauCeti.kineticLagrangian g x - V x.1 := by
  rfl

/-- Pointwise evaluation formula for `naturalLagrangian`. -/
@[simp]
theorem naturalLagrangian_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ) (x : E × E) :
    naturalLagrangian g V x = g x.1 x.2 x.2 / 2 - V x.1 := by
  rw [naturalLagrangian_def]
  dsimp only
  rw [kineticLagrangian_apply]

/-- The velocity derivative of `naturalLagrangian g V` at a symmetric metric point is `g q v`. -/
theorem fderiv_naturalLagrangian_snd {g : E → E →L[ℝ] E →L[ℝ] ℝ} (V : E → ℝ) {q : E}
    (hsymm : (g q).toBilinForm.IsSymm) (v : E) :
    fderiv ℝ (fun u ↦ naturalLagrangian g V (q, u)) v = g q v := by
  have h : (fun u ↦ naturalLagrangian g V (q, u)) = fun u ↦ kineticLagrangian g (q, u) - V q := by
    ext u
    simp [kineticLagrangian_apply]
  rw [h, fderiv_sub_const, fderiv_kineticLagrangian_snd hsymm v]

/-- The position derivative of `naturalLagrangian g V` in direction `u` is
`Dg_q(u)(v, v) / 2 - dV_q(u)`. -/
theorem fderiv_naturalLagrangian_fst {g : E → E →L[ℝ] E →L[ℝ] ℝ} {V : E → ℝ} {q : E}
    (hg : DifferentiableAt ℝ g q) (hV : DifferentiableAt ℝ V q) (v u : E) :
    fderiv ℝ (fun y ↦ naturalLagrangian g V (y, v)) q u =
      fderiv ℝ g q u v v / 2 - fderiv ℝ V q u := by
  have hkin : DifferentiableAt ℝ (fun y ↦ kineticLagrangian g (y, v)) q :=
    hg.kineticLagrangian.comp q (hasFDerivAt_prodMk_left q v).differentiableAt
  have hsub : (fun y ↦ naturalLagrangian g V (y, v)) =
      (fun y ↦ kineticLagrangian g (y, v)) - V := by
    ext y
    simp [kineticLagrangian_apply]
  rw [hsub, fderiv_sub hkin hV, sub_apply, fderiv_kineticLagrangian_fst hg v u]

/-- Joint differentiability of `naturalLagrangian g V` at `(q, v)` from differentiability of `g`
and `V` at `q`. -/
theorem differentiableAt_naturalLagrangian {g : E → E →L[ℝ] E →L[ℝ] ℝ} {V : E → ℝ}
    {x : E × E} (hg : DifferentiableAt ℝ g x.1) (hV : DifferentiableAt ℝ V x.1) :
    DifferentiableAt ℝ (naturalLagrangian g V) x := by
  have h : naturalLagrangian g V = fun y ↦ kineticLagrangian g y - V y.1 :=
    naturalLagrangian_def g V
  rw [h]
  exact hg.kineticLagrangian.sub (hV.comp x differentiableAt_fst)

/-- The Legendre map of `naturalLagrangian g V` at a symmetric metric point sends `(q, v)` to
`(q, g q v)`. -/
@[simp]
theorem linearLegendreMap_naturalLagrangian {g : E → E →L[ℝ] E →L[ℝ] ℝ} (V : E → ℝ) {q : E}
    (hsymm : (g q).toBilinForm.IsSymm) (v : E) :
    linearLegendreMap (naturalLagrangian g V) (q, v) = (q, g q v) :=
  Prod.ext (linearLegendreMap_fst _ _) (by
    rw [linearLegendreMap_snd]
    exact fderiv_naturalLagrangian_snd V hsymm v)

/-- **Euler–Lagrange equations for a natural mechanical Lagrangian.** On a finite-dimensional real
normed space, the Euler–Lagrange equation of `naturalLagrangian g V` along `(q, v)` at `t` with
acceleration `a` holds if and only if `a = -Γ(v, v) - g⁻¹(dV)`. -/
theorem eulerLagrange_naturalLagrangian_iff [FiniteDimensional ℝ E]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {V : E → ℝ} {q v : ℝ → E} {t : ℝ} {a : E}
    (hsymm : ∀ᶠ y in 𝓝 (q t), (g y).toBilinForm.IsSymm)
    (hnd : (g (q t)).toBilinForm.Nondegenerate) (hg : DifferentiableAt ℝ g (q t))
    (hV : DifferentiableAt ℝ V (q t)) (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ naturalLagrangian g V (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ naturalLagrangian g V (y, v t)) (q t)) t ↔
      a = -christoffelSecondKind g (q t) (v t) (v t) - (g (q t)).inverse (fderiv ℝ V (q t)) := by
  have hev : (fun s ↦ fderiv ℝ (fun u ↦ naturalLagrangian g V (q s, u)) (v s)) =ᶠ[𝓝 t]
      fun s ↦ g (q s) (v s) :=
    (hq.continuousAt.eventually hsymm).mono fun s hs ↦ fderiv_naturalLagrangian_snd V hs (v s)
  have hgq : HasDerivAt (fun s ↦ g (q s)) (fderiv ℝ g (q t) (v t)) t :=
    hg.hasFDerivAt.comp_hasDerivAt (l := g) t hq
  have hp := hgq.clm_apply hv
  have hinv := isInvertible_of_separatingLeft hnd.1
  rw [hev.hasDerivAt_iff]
  refine ⟨fun h ↦ eq_sub_of_add_eq (eq_neg_of_add_eq_zero_left (hnd.1 _ fun w ↦ ?_)), fun ha ↦ ?_⟩
  · have hw := congrArg (fun φ : E →L[ℝ] ℝ ↦ φ w) (h.unique hp)
    simp only [fderiv_naturalLagrangian_fst hg hV, add_apply] at hw
    have hV_inv : g (q t) ((g (q t)).inverse (fderiv ℝ V (q t))) w = fderiv ℝ V (q t) w :=
      congrArg (fun φ : E →L[ℝ] ℝ ↦ φ w) (hinv.self_apply_inverse (fderiv ℝ V (q t)))
    simp only [map_add, LinearMap.add_apply, ContinuousLinearMap.toBilinForm_apply,
      apply_christoffelSecondKind hnd, christoffelFirstKind_apply, hV_inv]
    linarith
  · convert hp using 1
    ext w
    have hV_inv : g (q t) ((g (q t)).inverse (fderiv ℝ V (q t))) w = fderiv ℝ V (q t) w :=
      congrArg (fun φ : E →L[ℝ] ℝ ↦ φ w) (hinv.self_apply_inverse (fderiv ℝ V (q t)))
    simp only [fderiv_naturalLagrangian_fst hg hV, add_apply, ha, map_sub, sub_apply, map_neg,
      neg_apply, apply_christoffelSecondKind hnd, christoffelFirstKind_apply, hV_inv]
    ring

/-- Equivalent characterization using `IsTimeDepEulerLagrange` for `naturalLagrangian g V`. -/
theorem isTimeDepEulerLagrange_naturalLagrangian_iff [FiniteDimensional ℝ E]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {V : E → ℝ} {q v : ℝ → E} {t : ℝ} {a : E}
    (hsymm : ∀ᶠ y in 𝓝 (q t), (g y).toBilinForm.IsSymm)
    (hnd : (g (q t)).toBilinForm.Nondegenerate) (hg : DifferentiableAt ℝ g (q t))
    (hV : DifferentiableAt ℝ V (q t)) (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    IsTimeDepEulerLagrange (fun x : ℝ × E × E ↦ naturalLagrangian g V x.2) q v t ↔
      a = -christoffelSecondKind g (q t) (v t) (v t) - (g (q t)).inverse (fderiv ℝ V (q t)) := by
  rw [isTimeDepEulerLagrange_autonomous_iff, and_iff_right hq]
  exact eulerLagrange_naturalLagrangian_iff hsymm hnd hg hV hq hv

end NaturalLagrangian

section KillingTensors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Levi-Civita covariant derivative `(∇_u K)(v, w)` of a field of bilinear forms `K` with
respect to the Christoffel symbols of `g` at `q`. -/
noncomputable def covDerivBilin (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q u v w : E) : ℝ :=
  fderiv ℝ K q u v w -
    K q (christoffelSecondKind g q u v) w -
    K q v (christoffelSecondKind g q u w)

/-- Definitional unfolding of `covDerivBilin`. -/
theorem covDerivBilin_def (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q u v w : E) :
    covDerivBilin g K q u v w =
      fderiv ℝ K q u v w -
        K q (christoffelSecondKind g q u v) w -
        K q v (christoffelSecondKind g q u w) := by
  rfl

/-- Pointwise evaluation formula for `covDerivBilin`. -/
@[simp]
theorem covDerivBilin_apply (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q u v w : E) :
    covDerivBilin g K q u v w =
      fderiv ℝ K q u v w -
        K q (christoffelSecondKind g q u v) w -
        K q v (christoffelSecondKind g q u w) := by
  rfl

private lemma covDerivBilin_add_left (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q u₁ u₂ v w : E) :
    covDerivBilin g K q (u₁ + u₂) v w =
      covDerivBilin g K q u₁ v w + covDerivBilin g K q u₂ v w := by
  simp only [covDerivBilin_apply, map_add, add_apply]
  ring

private lemma covDerivBilin_smul_left (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q : E) (c : ℝ) (u v w : E) :
    covDerivBilin g K q (c • u) v w = c * covDerivBilin g K q u v w := by
  simp only [covDerivBilin_apply, map_smul, smul_apply, smul_eq_mul]
  ring

private lemma covDerivBilin_add_mid (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q u v₁ v₂ w : E) :
    covDerivBilin g K q u (v₁ + v₂) w =
      covDerivBilin g K q u v₁ w + covDerivBilin g K q u v₂ w := by
  simp only [covDerivBilin_apply, map_add, add_apply]
  ring

private lemma covDerivBilin_smul_mid (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q : E) (c : ℝ) (u v w : E) :
    covDerivBilin g K q u (c • v) w = c * covDerivBilin g K q u v w := by
  simp only [covDerivBilin_apply, map_smul, smul_apply, smul_eq_mul]
  ring

private lemma covDerivBilin_add_right (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q u v w₁ w₂ : E) :
    covDerivBilin g K q u v (w₁ + w₂) =
      covDerivBilin g K q u v w₁ + covDerivBilin g K q u v w₂ := by
  simp only [covDerivBilin_apply, map_add]
  ring

private lemma covDerivBilin_smul_right (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q : E) (c : ℝ) (u v w : E) :
    covDerivBilin g K q u v (c • w) = c * covDerivBilin g K q u v w := by
  simp only [covDerivBilin_apply, map_smul, smul_eq_mul]
  ring

private lemma covDerivBilin_sum_left {ι : Type*} (s : Finset ι) (g K : E → E →L[ℝ] E →L[ℝ] ℝ)
    (q : E) (u : ι → E) (v w : E) :
    covDerivBilin g K q (∑ i ∈ s, u i) v w = ∑ i ∈ s, covDerivBilin g K q (u i) v w := by
  classical
  induction s using Finset.induction with
  | empty => simp [covDerivBilin_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, covDerivBilin_add_left, ih, Finset.sum_insert ha]

private lemma covDerivBilin_sum_mid {ι : Type*} (s : Finset ι) (g K : E → E →L[ℝ] E →L[ℝ] ℝ)
    (q u : E) (v : ι → E) (w : E) :
    covDerivBilin g K q u (∑ i ∈ s, v i) w = ∑ i ∈ s, covDerivBilin g K q u (v i) w := by
  classical
  induction s using Finset.induction with
  | empty => simp [covDerivBilin_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, covDerivBilin_add_mid, ih, Finset.sum_insert ha]

private lemma covDerivBilin_sum_right {ι : Type*} (s : Finset ι) (g K : E → E →L[ℝ] E →L[ℝ] ℝ)
    (q u v : E) (w : ι → E) :
    covDerivBilin g K q u v (∑ i ∈ s, w i) = ∑ i ∈ s, covDerivBilin g K q u v (w i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [covDerivBilin_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, covDerivBilin_add_right, ih, Finset.sum_insert ha]

private lemma covDerivBilin_comm_right {g K : E → E →L[ℝ] E →L[ℝ] ℝ} {q : E}
    (hK : ∀ᶠ y in 𝓝 q, (K y).toBilinForm.IsSymm) (u v w : E) :
    covDerivBilin g K q u v w = covDerivBilin g K q u w v := by
  have hc : ∀ᶠ y in 𝓝 q, ∀ a b, K y a b = K y b a := hK.mono fun _ h ↦ isSymm_toBilinForm_iff.1 h
  have hKq := isSymm_toBilinForm_iff.1 hK.self_of_nhds
  simp only [covDerivBilin_apply, fderiv_apply_apply_comm (hc.mono fun _ h ↦ h v w) u]
  rw [hKq (christoffelSecondKind g q u v) w, hKq v (christoffelSecondKind g q u w)]
  ring

/-- The quadratic Killing residual `(∇_v K)(v, v)` at position `q` and velocity `v`. -/
noncomputable def quadraticKillingResidual (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q v : E) : ℝ :=
  covDerivBilin g K q v v v

/-- Definitional unfolding of `quadraticKillingResidual`. -/
theorem quadraticKillingResidual_def (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q v : E) :
    quadraticKillingResidual g K q v = covDerivBilin g K q v v v := by
  rfl

/-- Pointwise evaluation formula for `quadraticKillingResidual`. -/
@[simp]
theorem quadraticKillingResidual_apply (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (q v : E) :
    quadraticKillingResidual g K q v = covDerivBilin g K q v v v := by
  rfl

/-- For a symmetric form `K q`, the quadratic Killing residual simplifies to
`DK_q(v)(v, v) - 2 K_q(Γ(v, v), v)`. -/
theorem quadraticKillingResidual_eq_of_isSymm {g K : E → E →L[ℝ] E →L[ℝ] ℝ} {q : E}
    (hK : (K q).toBilinForm.IsSymm) (v : E) :
    quadraticKillingResidual g K q v =
      fderiv ℝ K q v v v - 2 * K q (christoffelSecondKind g q v v) v := by
  rw [quadraticKillingResidual_apply, covDerivBilin_apply,
    isSymm_toBilinForm_iff.1 hK v (christoffelSecondKind g q v v)]
  ring

/-- **Polarization equivalence for the quadratic Killing equation.** When `K` is symmetric near
`q`, `(∇_v K)(v, v) = 0` for all `v` if and only if the cyclic symmetrization
`(∇_u K)(v, w) + (∇_v K)(w, u) + (∇_w K)(u, v)` vanishes identically. -/
theorem covDerivBilin_cyclic_eq_zero_iff {g K : E → E →L[ℝ] E →L[ℝ] ℝ} {q : E}
    (hK : ∀ᶠ y in 𝓝 q, (K y).toBilinForm.IsSymm) :
    (∀ v : E, quadraticKillingResidual g K q v = 0) ↔
      ∀ u v w : E,
        covDerivBilin g K q u v w + covDerivBilin g K q v w u + covDerivBilin g K q w u v = 0 := by
  constructor
  · intro hkill u v w
    let S : E → E → E → ℝ := fun a b c ↦
      covDerivBilin g K q a b c + covDerivBilin g K q b c a + covDerivBilin g K q c a b
    have hSdiag : ∀ x : E, S x x x = 0 := fun x ↦ by
      have hx := hkill x
      rw [quadraticKillingResidual_apply] at hx
      dsimp only [S]
      rw [hx]
      ring
    have hS12 : ∀ a b c : E, S a b c = S b a c := fun a b c ↦ by
      dsimp only [S]
      rw [covDerivBilin_comm_right hK a b c, covDerivBilin_comm_right hK b c a,
        covDerivBilin_comm_right hK c a b]
      ring
    have hS23 : ∀ a b c : E, S a b c = S a c b := fun a b c ↦ by
      dsimp only [S]
      rw [covDerivBilin_comm_right hK a b c, covDerivBilin_comm_right hK b c a,
        covDerivBilin_comm_right hK c a b]
      ring
    have hSadd1 : ∀ a₁ a₂ b c : E, S (a₁ + a₂) b c = S a₁ b c + S a₂ b c := fun a₁ a₂ b c ↦ by
      simp only [S, covDerivBilin_add_left, covDerivBilin_add_mid, covDerivBilin_add_right]
      ring
    have hSadd2 : ∀ a b₁ b₂ c : E, S a (b₁ + b₂) c = S a b₁ c + S a b₂ c := fun a b₁ b₂ c ↦ by
      rw [hS12, hSadd1, hS12 b₁ a c, hS12 b₂ a c]
    have hSadd3 : ∀ a b c₁ c₂ : E, S a b (c₁ + c₂) = S a b c₁ + S a b c₂ := fun a b c₁ c₂ ↦ by
      rw [hS23, hSadd2, hS23 a c₁ b, hS23 a c₂ b]
    have hpair : ∀ x y : E,
        S (x + y) (x + y) (x + y) - S x x x - S y y y = 3 * (S x x y + S x y y) := fun x y ↦ by
      have hxyx : S x y x = S x x y := hS23 x y x
      have hyxx : S y x x = S x x y := (hS12 y x x).trans (hS23 x y x)
      have hyxy : S y x y = S x y y := hS12 y x y
      have hyyx : S y y x = S x y y := (hS23 y y x).trans (hS12 y x y)
      simp only [hSadd1, hSadd2, hSadd3, hxyx, hyxx, hyxy, hyyx]
      ring
    have h3 : S (u + v + w) (u + v + w) (u + v + w) -
        S (u + v) (u + v) (u + v) - S (v + w) (v + w) (v + w) - S (w + u) (w + u) (w + u) +
        S u u u + S v v v + S w w w = 6 * S u v w := by
      have h12 := hpair (u + v) w
      have huv := hpair u v
      have hvw := hpair v w
      have hwu := hpair w u
      have hwuv : S w w u + S w u u = S u u w + S u w w := by
        rw [hS23 w w u, hS12 w u w, hS12 w u u, hS23 u w u]
        ring
      have hS_uv_w : S (u + v) (u + v) w = S u u w + 2 * S u v w + S v v w := by
        simp only [hSadd1, hSadd2, hS12 v u w]
        ring
      have hS_w_uv : S (u + v) w w = S u w w + S v w w := by
        simp only [hSadd1]
      linarith
    have hzero : 6 * S u v w = 0 := by
      rw [← h3, hSdiag, hSdiag, hSdiag, hSdiag, hSdiag, hSdiag, hSdiag]
      ring
    linarith
  · intro hcyc v
    have h := hcyc v v v
    rw [quadraticKillingResidual_apply]
    linarith

/-- A field of bilinear forms `K` is a **quadratic Killing tensor** on `U : Set E` for `g` when
each `K q` is symmetric and `quadraticKillingResidual g K q v = 0` for all `q ∈ U` and `v : E`. -/
def IsQuadraticKillingTensorOn (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : Prop :=
  ∀ q ∈ U, (K q).toBilinForm.IsSymm ∧ ∀ v : E, quadraticKillingResidual g K q v = 0

/-- Definitional unfolding of `IsQuadraticKillingTensorOn`. -/
theorem isQuadraticKillingTensorOn_def (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) :
    IsQuadraticKillingTensorOn g K U =
      (∀ q ∈ U, (K q).toBilinForm.IsSymm ∧ ∀ v : E, quadraticKillingResidual g K q v = 0) := by
  rfl

/-- Characterization of `IsQuadraticKillingTensorOn`. -/
@[simp]
theorem isQuadraticKillingTensorOn_iff (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) :
    IsQuadraticKillingTensorOn g K U ↔
      ∀ q ∈ U, (K q).toBilinForm.IsSymm ∧ ∀ v : E, quadraticKillingResidual g K q v = 0 := by
  rfl

/-- On an open domain `U`, `IsQuadraticKillingTensorOn g K U` is equivalent to symmetry of `K` on
`U` together with the cyclic Killing equation
`(∇_u K)(v, w) + (∇_v K)(w, u) + (∇_w K)(u, v) = 0`. -/
theorem isQuadraticKillingTensorOn_iff_cyclic {g K : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    (hU : IsOpen U) :
    IsQuadraticKillingTensorOn g K U ↔
      ∀ q ∈ U, (K q).toBilinForm.IsSymm ∧
        ∀ u v w : E,
          covDerivBilin g K q u v w + covDerivBilin g K q v w u + covDerivBilin g K q w u v =
            0 := by
  constructor
  · intro h q hq
    refine ⟨(h q hq).1, (covDerivBilin_cyclic_eq_zero_iff ?_).1 (h q hq).2⟩
    exact eventually_of_mem (hU.mem_nhds hq) fun y hy ↦ (h y hy).1
  · intro h q hq
    refine ⟨(h q hq).1, (covDerivBilin_cyclic_eq_zero_iff ?_).2 (h q hq).2⟩
    exact eventually_of_mem (hU.mem_nhds hq) fun y hy ↦ (h y hy).1

/-- A potential `V` and gauge function `f` form a **Killing compatibility pair** with `(g, K)` on
`U : Set E` when `2 K_q(v, g_q⁻¹(dV_q)) + df_q(v) = 0` for all `q ∈ U` and `v : E`. -/
def IsKillingPotentialPairOn (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (V f : E → ℝ) (U : Set E) : Prop :=
  ∀ q ∈ U, ∀ v : E, 2 * K q v ((g q).inverse (fderiv ℝ V q)) + fderiv ℝ f q v = 0

/-- Definitional unfolding of `IsKillingPotentialPairOn`. -/
theorem isKillingPotentialPairOn_def (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (V f : E → ℝ) (U : Set E) :
    IsKillingPotentialPairOn g K V f U =
      (∀ q ∈ U, ∀ v : E, 2 * K q v ((g q).inverse (fderiv ℝ V q)) + fderiv ℝ f q v = 0) := by
  rfl

/-- Characterization of `IsKillingPotentialPairOn`. -/
@[simp]
theorem isKillingPotentialPairOn_iff (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (V f : E → ℝ) (U : Set E) :
    IsKillingPotentialPairOn g K V f U ↔
      ∀ q ∈ U, ∀ v : E, 2 * K q v ((g q).inverse (fderiv ℝ V q)) + fderiv ℝ f q v = 0 := by
  rfl

/-- The quadratic conserved charge `K_q(v, v) - f(q)` associated with a symmetric `(0, 2)`-tensor
`K` and scalar function `f`. -/
noncomputable def quadraticCharge (K : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (q v : E) : ℝ :=
  K q v v - f q

/-- Definitional unfolding of `quadraticCharge`. -/
theorem quadraticCharge_def (K : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (q v : E) :
    quadraticCharge K f q v = K q v v - f q := by
  rfl

/-- Pointwise evaluation formula for `quadraticCharge`. -/
@[simp]
theorem quadraticCharge_apply (K : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) (q v : E) :
    quadraticCharge K f q v = K q v v - f q := by
  rfl

/-- **Exact derivative of the quadratic charge along an Euler–Lagrange curve.** For a natural
mechanical Lagrangian `naturalLagrangian g V`, the time derivative of
`quadraticCharge K f (q s) (v s)` equals the quadratic Killing residual minus the Killing potential
compatibility residual. -/
theorem hasDerivAt_quadraticCharge_of_eulerLagrange [FiniteDimensional ℝ E]
    {g K : E → E →L[ℝ] E →L[ℝ] ℝ} {V f : E → ℝ} {q v : ℝ → E} {t : ℝ}
    (hsymm : ∀ᶠ y in 𝓝 (q t), (g y).toBilinForm.IsSymm)
    (hnd : (g (q t)).toBilinForm.Nondegenerate) (hg : DifferentiableAt ℝ g (q t))
    (hV : DifferentiableAt ℝ V (q t)) (hK : DifferentiableAt ℝ K (q t))
    (hKsymm : (K (q t)).toBilinForm.IsSymm) (hf : DifferentiableAt ℝ f (q t))
    (hq : HasDerivAt q (v t) t) (hv : DifferentiableAt ℝ v t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ naturalLagrangian g V (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ naturalLagrangian g V (y, v t)) (q t)) t) :
    HasDerivAt (fun s ↦ quadraticCharge K f (q s) (v s))
      (quadraticKillingResidual g K (q t) (v t) -
        (2 * K (q t) (v t) ((g (q t)).inverse (fderiv ℝ V (q t))) + fderiv ℝ f (q t) (v t))) t := by
  have ha := (eulerLagrange_naturalLagrangian_iff hsymm hnd hg hV hq hv.hasDerivAt).1 hEL
  have hKq : HasDerivAt (fun s ↦ K (q s)) (fderiv ℝ K (q t) (v t)) t :=
    hK.hasFDerivAt.comp_hasDerivAt (l := K) t hq
  have hKvv : HasDerivAt (fun s ↦ K (q s) (v s) (v s))
      (fderiv ℝ K (q t) (v t) (v t) (v t) + K (q t) (deriv v t) (v t) +
        K (q t) (v t) (deriv v t)) t := by
    simpa only [add_apply] using (hKq.clm_apply hv.hasDerivAt).clm_apply hv.hasDerivAt
  have hfq : HasDerivAt (fun s ↦ f (q s)) (fderiv ℝ f (q t) (v t)) t :=
    hf.hasFDerivAt.comp_hasDerivAt (l := f) t hq
  refine (hKvv.sub hfq).congr_deriv ?_
  rw [isSymm_toBilinForm_iff.1 hKsymm (deriv v t) (v t),
    quadraticKillingResidual_eq_of_isSymm hKsymm, ha, map_sub, map_neg]
  have hsymK : K (q t) (christoffelSecondKind g (q t) (v t) (v t)) (v t) =
      K (q t) (v t) (christoffelSecondKind g (q t) (v t) (v t)) :=
    isSymm_toBilinForm_iff.1 hKsymm _ _
  rw [hsymK]
  ring

/-- **Conservation of the quadratic Killing charge.** On a preconnected set of times `I`, along a
curve `(q, v)` satisfying the Euler–Lagrange equations of `naturalLagrangian g V` inside `U`, if
`K` is a quadratic Killing tensor on `U` and `(V, f)` is a Killing compatibility pair on `U`, then
`quadraticCharge K f (q s) (v s) = quadraticCharge K f (q t) (v t)`. -/
theorem quadraticCharge_eq_of_killing [FiniteDimensional ℝ E]
    {g K : E → E →L[ℝ] E →L[ℝ] ℝ} {V f : E → ℝ} {q v : ℝ → E} {I : Set ℝ} {U : Set E}
    (hI : IsPreconnected I)
    (hsymm : ∀ r ∈ I, ∀ᶠ y in 𝓝 (q r), (g y).toBilinForm.IsSymm)
    (hnd : ∀ r ∈ I, (g (q r)).toBilinForm.Nondegenerate)
    (hg : ∀ r ∈ I, DifferentiableAt ℝ g (q r))
    (hV : ∀ r ∈ I, DifferentiableAt ℝ V (q r))
    (hK : ∀ r ∈ I, DifferentiableAt ℝ K (q r))
    (hf : ∀ r ∈ I, DifferentiableAt ℝ f (q r))
    (hq_mem : ∀ r ∈ I, q r ∈ U)
    (hEL : ∀ r ∈ I, IsTimeDepEulerLagrange (fun x : ℝ × E × E ↦ naturalLagrangian g V x.2) q v r)
    (hv : ∀ r ∈ I, DifferentiableAt ℝ v r)
    (hKill : IsQuadraticKillingTensorOn g K U)
    (hPair : IsKillingPotentialPairOn g K V f U)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    quadraticCharge K f (q s) (v s) = quadraticCharge K f (q t) (v t) := by
  have hd : ∀ r ∈ I, HasDerivWithinAt (fun u ↦ quadraticCharge K f (q u) (v u)) 0 I r := by
    intro r hr
    obtain ⟨hqr, hELr⟩ := (isTimeDepEulerLagrange_autonomous_iff (naturalLagrangian g V) q v r).1
      (hEL r hr)
    obtain ⟨hKsymm, hKres⟩ := hKill (q r) (hq_mem r hr)
    have hPr := hPair (q r) (hq_mem r hr) (v r)
    have hdr := hasDerivAt_quadraticCharge_of_eulerLagrange (hsymm r hr) (hnd r hr) (hg r hr)
      (hV r hr) (hK r hr) hKsymm (hf r hr) hqr (hv r hr) hELr
    rw [hKres (v r), hPr, sub_self] at hdr
    exact hdr.hasDerivWithinAt
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ quadraticCharge K f (q u) (v u)) (f' := fun _ ↦ 0) (C := 0) hd
    (fun _ _ ↦ by simp) (isPreconnected_iff_ordConnected.1 hI).convex ht hs
  simpa [sub_eq_zero] using h

end KillingTensors

section CoordinateFin

/-- Coordinate expression of the covariant derivative `covDerivBilin` on `Fin n → ℝ` in terms of
partial derivatives along the standard basis vectors `Pi.single i 1`. -/
theorem covDerivBilin_basis_eq_sum_fin {n : ℕ}
    {g K : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} {q : Fin n → ℝ}
    (hK : DifferentiableAt ℝ K q) (i j k : Fin n) :
    covDerivBilin g K q (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) =
      fderiv ℝ (fun y ↦ K y (Pi.single j 1) (Pi.single k 1)) q (Pi.single i 1) -
        ∑ l : Fin n, christoffelSecondKind g q (Pi.single i 1) (Pi.single j 1) l *
          K q (Pi.single l 1) (Pi.single k 1) -
        ∑ l : Fin n, christoffelSecondKind g q (Pi.single i 1) (Pi.single k 1) l *
          K q (Pi.single j 1) (Pi.single l 1) := by
  rw [covDerivBilin_apply, fderiv_clm_apply_const_apply₂ hK]
  have h1 : christoffelSecondKind g q (Pi.single i 1) (Pi.single j 1) =
      ∑ l : Fin n, christoffelSecondKind g q (Pi.single i 1) (Pi.single j 1) l •
        Pi.single (M := fun _ ↦ ℝ) l 1 :=
    pi_eq_sum_univ' _
  have h2 : christoffelSecondKind g q (Pi.single i 1) (Pi.single k 1) =
      ∑ l : Fin n, christoffelSecondKind g q (Pi.single i 1) (Pi.single k 1) l •
        Pi.single (M := fun _ ↦ ℝ) l 1 :=
    pi_eq_sum_univ' _
  conv_lhs =>
    rw [h1, h2]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul]

/-- Coordinate expansion of `quadraticKillingResidual` on `Fin n → ℝ` in terms of the standard
basis `Pi.single i 1`. -/
theorem quadraticKillingResidual_eq_sum_fin {n : ℕ}
    (g K : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ) (q v : Fin n → ℝ) :
    quadraticKillingResidual g K q v =
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        v i * v j * v k * covDerivBilin g K q (Pi.single i 1) (Pi.single j 1) (Pi.single k 1) := by
  have hv : v = ∑ i : Fin n, v i • Pi.single (M := fun _ ↦ ℝ) i 1 := pi_eq_sum_univ' v
  rw [quadraticKillingResidual_apply]
  conv_lhs => rw [hv]
  rw [covDerivBilin_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [covDerivBilin_smul_left, covDerivBilin_sum_mid, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covDerivBilin_smul_mid, covDerivBilin_sum_right, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [covDerivBilin_smul_right]
  ring

/-- Coordinate expansion of the Killing potential compatibility residual on `Fin n → ℝ` in
terms of the standard basis `Pi.single i 1` and inverse metric matrix. -/
theorem isKillingPotentialPairOn_eq_sum_fin {n : ℕ}
    {g K : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} {V f : (Fin n → ℝ) → ℝ}
    {q : Fin n → ℝ} (hsymm : (g q).toBilinForm.IsSymm) (hnd : (g q).toBilinForm.Nondegenerate)
    (v : Fin n → ℝ) :
    2 * K q v ((g q).inverse (fderiv ℝ V q)) + fderiv ℝ f q v =
      ∑ i : Fin n, v i *
        (2 * ∑ j : Fin n, ∑ k : Fin n, K q (Pi.single i 1) (Pi.single j 1) *
            ((Matrix.of fun a b ↦ g q (Pi.single a 1) (Pi.single b 1))⁻¹ j k *
              fderiv ℝ V q (Pi.single k 1)) +
          fderiv ℝ f q (Pi.single i 1)) := by
  let b := Pi.basisFun ℝ (Fin n)
  have hb : ∀ i : Fin n, b i = Pi.single (M := fun _ ↦ ℝ) i 1 := fun i ↦
    Pi.basisFun_apply ℝ (Fin n) i
  have hmat : LinearMap.toMatrix₂ b b (g q).toBilinForm =
      Matrix.of fun a c ↦ g q (Pi.single a 1) (Pi.single c 1) := by
    ext a c
    simp [LinearMap.toMatrix₂_apply, hb]
  have hcoord : ∀ j : Fin n,
      (g q).inverse (fderiv ℝ V q) j =
        ∑ k : Fin n, (Matrix.of fun a c ↦ g q (Pi.single a 1) (Pi.single c 1))⁻¹ j k *
          fderiv ℝ V q (Pi.single k 1) := by
    intro j
    have hinv := isInvertible_of_separatingLeft hnd.1
    have hrep := hnd.repr_eq_sum_inv_toMatrix₂_mul_apply b ((g q).inverse (fderiv ℝ V q)) j
    rw [Pi.basisFun_repr, hmat] at hrep
    rw [hrep]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : (g q).toBilinForm (b k) ((g q).inverse (fderiv ℝ V q)) =
        fderiv ℝ V q (Pi.single k 1) := by
      rw [ContinuousLinearMap.toBilinForm_apply, hb,
        isSymm_toBilinForm_iff.1 hsymm (Pi.single k 1) ((g q).inverse (fderiv ℝ V q))]
      exact congrArg (fun φ : (Fin n → ℝ) →L[ℝ] ℝ ↦ φ (Pi.single k 1))
        (hinv.self_apply_inverse (fderiv ℝ V q))
    rw [hk]
  have hv : v = ∑ i : Fin n, v i • Pi.single (M := fun _ ↦ ℝ) i 1 := pi_eq_sum_univ' v
  have hginv : (g q).inverse (fderiv ℝ V q) =
      ∑ j : Fin n, (g q).inverse (fderiv ℝ V q) j • Pi.single (M := fun _ ↦ ℝ) j 1 :=
    pi_eq_sum_univ' _
  conv_lhs =>
    rw [hv, map_sum, map_sum]
    simp only [map_smul, sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : K q (Pi.single i 1) ((g q).inverse (fderiv ℝ V q)) =
      ∑ j : Fin n, ∑ k : Fin n, K q (Pi.single i 1) (Pi.single j 1) *
        ((Matrix.of fun a b ↦ g q (Pi.single a 1) (Pi.single b 1))⁻¹ j k *
          fderiv ℝ V q (Pi.single k 1)) := by
    conv_lhs =>
      rw [hginv, map_sum]
      simp only [map_smul, smul_eq_mul, hcoord]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hinner]
  ring

/-- Coordinate characterization of `IsKillingPotentialPairOn` on `Fin n → ℝ` in terms of the
inverse metric matrix `(Matrix.of fun a b ↦ g q (Pi.single a 1) (Pi.single b 1))⁻¹` and partial
derivatives along `Pi.single i 1`. -/
theorem isKillingPotentialPairOn_iff_fin {n : ℕ}
    {g K : (Fin n → ℝ) → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) →L[ℝ] ℝ} {V f : (Fin n → ℝ) → ℝ}
    {U : Set (Fin n → ℝ)}
    (hsymm : ∀ q ∈ U, (g q).toBilinForm.IsSymm)
    (hnd : ∀ q ∈ U, (g q).toBilinForm.Nondegenerate) :
    IsKillingPotentialPairOn g K V f U ↔
      ∀ q ∈ U, ∀ i : Fin n,
        2 * ∑ j : Fin n, ∑ k : Fin n, K q (Pi.single i 1) (Pi.single j 1) *
            ((Matrix.of fun a b ↦ g q (Pi.single a 1) (Pi.single b 1))⁻¹ j k *
              fderiv ℝ V q (Pi.single k 1)) +
          fderiv ℝ f q (Pi.single i 1) = 0 := by
  constructor
  · intro h q hq i
    have hi := h q hq (Pi.single i 1)
    rw [isKillingPotentialPairOn_eq_sum_fin (hsymm q hq) (hnd q hq)] at hi
    simpa only [Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] using hi
  · intro h q hq v
    rw [isKillingPotentialPairOn_eq_sum_fin (hsymm q hq) (hnd q hq)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [h q hq i, mul_zero]

end CoordinateFin

section HamiltonianBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The **natural mechanical Hamiltonian** `H(q, p) = p(g_q⁻¹ p) / 2 + V(q)` on the linear
cotangent space `E × StrongDual ℝ E`. -/
noncomputable def naturalHamiltonian (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ)
    (z : E × StrongDual ℝ E) : ℝ :=
  z.2 ((g z.1).inverse z.2) / 2 + V z.1

/-- Definitional unfolding of `naturalHamiltonian`. -/
theorem naturalHamiltonian_def (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ) :
    naturalHamiltonian g V = fun z ↦ z.2 ((g z.1).inverse z.2) / 2 + V z.1 := by
  rfl

/-- Pointwise evaluation formula for `naturalHamiltonian`. -/
@[simp]
theorem naturalHamiltonian_apply (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ)
    (z : E × StrongDual ℝ E) :
    naturalHamiltonian g V z = z.2 ((g z.1).inverse z.2) / 2 + V z.1 := by
  rfl

/-- The Legendre Hamiltonian of `naturalLagrangian g V` with inverse velocity map `(q, p) ↦ g_q⁻¹ p`
equals `naturalHamiltonian g V` everywhere. -/
theorem legendreHamiltonian_naturalLagrangian (g : E → E →L[ℝ] E →L[ℝ] ℝ) (V : E → ℝ)
    (z : E × StrongDual ℝ E) :
    legendreHamiltonian (naturalLagrangian g V) (fun y ↦ (g y.1).inverse y.2) z =
      naturalHamiltonian g V z := by
  rw [legendreHamiltonian_apply, naturalLagrangian_apply, naturalHamiltonian_apply]
  by_cases h : (g z.1).IsInvertible
  · rw [h.self_apply_inverse]
    ring
  · simp [inverse_of_not_isInvertible h]

/-- The quadratic Killing charge pulled back to phase space:
`Φ(q, p) = quadraticCharge K f q (g_q⁻¹ p)`. -/
noncomputable def quadraticPhaseCharge (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ)
    (z : E × StrongDual ℝ E) : ℝ :=
  quadraticCharge K f z.1 ((g z.1).inverse z.2)

/-- Definitional unfolding of `quadraticPhaseCharge`. -/
theorem quadraticPhaseCharge_def (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ) :
    quadraticPhaseCharge g K f = fun z ↦ quadraticCharge K f z.1 ((g z.1).inverse z.2) := by
  rfl

/-- Pointwise evaluation formula for `quadraticPhaseCharge`. -/
@[simp]
theorem quadraticPhaseCharge_apply (g K : E → E →L[ℝ] E →L[ℝ] ℝ) (f : E → ℝ)
    (z : E × StrongDual ℝ E) :
    quadraticPhaseCharge g K f z =
      K z.1 ((g z.1).inverse z.2) ((g z.1).inverse z.2) - f z.1 := by
  rw [quadraticPhaseCharge_def]
  dsimp only
  rw [quadraticCharge_apply]

variable [FiniteDimensional ℝ E]

/-- Along the Legendre map of `naturalLagrangian g V`, `quadraticPhaseCharge` recovers
`quadraticCharge`. -/
theorem quadraticPhaseCharge_linearLegendreMap {g K : E → E →L[ℝ] E →L[ℝ] ℝ} (V f : E → ℝ)
    {q : E} (hsymm : (g q).toBilinForm.IsSymm) (hnd : (g q).toBilinForm.Nondegenerate)
    (v : E) :
    quadraticPhaseCharge g K f (linearLegendreMap (naturalLagrangian g V) (q, v)) =
      quadraticCharge K f q v := by
  have hinv := isInvertible_of_separatingLeft hnd.1
  rw [linearLegendreMap_naturalLagrangian V hsymm v, quadraticPhaseCharge_apply,
    hinv.inverse_apply_self, quadraticCharge_apply]

private lemma differentiableAt_inverse_apply_phase {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {z : E × StrongDual ℝ E} (hnd : (g z.1).toBilinForm.Nondegenerate)
    (hg : DifferentiableAt ℝ g z.1) :
    DifferentiableAt ℝ (fun y : E × StrongDual ℝ E ↦ (g y.1).inverse y.2) z := by
  have hinv := isInvertible_of_separatingLeft hnd.1
  have h1 : DifferentiableAt ℝ (fun y : E × StrongDual ℝ E ↦ g y.1) z :=
    hg.comp z differentiableAt_fst
  exact (h1.clm_inverse_of_completeSpace hinv).clm_apply differentiableAt_snd

/-- The Hamiltonian vector field of `naturalHamiltonian g V` at `z = (q, p)` with `v = g_q⁻¹ p` is
`(v, ∂_q L(q, v))`. -/
theorem hamiltonianVectorField_naturalHamiltonian {g : E → E →L[ℝ] E →L[ℝ] ℝ} {V : E → ℝ}
    {z : E × StrongDual ℝ E} (hsymm : (g z.1).toBilinForm.IsSymm)
    (hnd : (g z.1).toBilinForm.Nondegenerate) (hg : DifferentiableAt ℝ g z.1)
    (hV : DifferentiableAt ℝ V z.1) :
    (strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (naturalHamiltonian g V) z =
      ((g z.1).inverse z.2,
        fderiv ℝ (fun y ↦ naturalLagrangian g V (y, (g z.1).inverse z.2)) z.1) := by
  have hH : naturalHamiltonian g V =
      legendreHamiltonian (naturalLagrangian g V) (fun y ↦ (g y.1).inverse y.2) :=
    funext fun y ↦ (legendreHamiltonian_naturalLagrangian g V y).symm
  have hinv := isInvertible_of_separatingLeft hnd.1
  have hp : fderiv ℝ (fun u ↦ naturalLagrangian g V (z.1, u)) ((g z.1).inverse z.2) = z.2 := by
    rw [fderiv_naturalLagrangian_snd V hsymm, hinv.self_apply_inverse]
  rw [hH]
  exact hamiltonianVectorField_legendreHamiltonian
    (differentiableAt_inverse_apply_phase hnd hg)
    (differentiableAt_naturalLagrangian hg hV) hp

/-- **Poisson bracket of `naturalHamiltonian` and `quadraticPhaseCharge`.** At any phase point
`z = (q, p)` with velocity `v = g_q⁻¹ p`, `{H, Φ}(z)` equals the negative of the quadratic Killing
residual minus the Killing potential compatibility residual. -/
theorem poissonBracket_naturalHamiltonian_quadraticPhaseCharge
    {g K : E → E →L[ℝ] E →L[ℝ] ℝ} {V f : E → ℝ} {z : E × StrongDual ℝ E}
    (hsymm : ∀ᶠ y in 𝓝 z.1, (g y).toBilinForm.IsSymm)
    (hnd : (g z.1).toBilinForm.Nondegenerate) (hg : DifferentiableAt ℝ g z.1)
    (hV : DifferentiableAt ℝ V z.1) (hK : DifferentiableAt ℝ K z.1)
    (hKsymm : (K z.1).toBilinForm.IsSymm) (hf : DifferentiableAt ℝ f z.1) :
    (strongDualCotangentSymplecticForm (V := E)).poissonBracket
        (naturalHamiltonian g V) (quadraticPhaseCharge g K f) z =
      -(quadraticKillingResidual g K z.1 ((g z.1).inverse z.2) -
        (2 * K z.1 ((g z.1).inverse z.2) ((g z.1).inverse (fderiv ℝ V z.1)) +
          fderiv ℝ f z.1 ((g z.1).inverse z.2))) := by
  let ω := strongDualCotangentSymplecticForm (V := E)
  let v := (g z.1).inverse z.2
  let δp : StrongDual ℝ E := fderiv ℝ (fun y ↦ naturalLagrangian g V (y, v)) z.1
  let w : E × StrongDual ℝ E → E := fun y ↦ (g y.1).inverse y.2
  let w' : E × StrongDual ℝ E →L[ℝ] E :=
    (g z.1).inverse.comp (snd ℝ E (StrongDual ℝ E)) -
      (g z.1).inverse.comp (((fderiv ℝ g z.1).comp (fst ℝ E (StrongDual ℝ E))).flip v)
  have hinv := isInvertible_of_separatingLeft hnd.1
  have hg1 : HasFDerivAt (fun y : E × StrongDual ℝ E ↦ g y.1)
      ((fderiv ℝ g z.1).comp (fst ℝ E (StrongDual ℝ E))) z :=
    hg.hasFDerivAt.comp z hasFDerivAt_fst
  have hw_fderiv : HasFDerivAt w w' z := by
    have hinv_deriv := (hg1.clm_inverse_of_completeSpace hinv).clm_apply hasFDerivAt_snd
    refine hinv_deriv.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp [w', v, sub_eq_add_neg]
  have hKw : HasFDerivAt (fun y : E × StrongDual ℝ E ↦ K y.1 (w y) (w y))
      ((((fderiv ℝ K z.1).comp (fst ℝ E (StrongDual ℝ E))).flip v).flip v +
        ((K z.1).flip v).comp w' + (K z.1 v).comp w') z := by
    have hK1 : HasFDerivAt (fun y : E × StrongDual ℝ E ↦ K y.1)
        ((fderiv ℝ K z.1).comp (fst ℝ E (StrongDual ℝ E))) z :=
      hK.hasFDerivAt.comp z hasFDerivAt_fst
    have h := (hK1.clm_apply hw_fderiv).clm_apply hw_fderiv
    refine h.congr_fderiv (ContinuousLinearMap.ext fun δ ↦ ?_)
    simp only [add_apply, coe_comp, Function.comp_apply, flip_apply, coe_fst', v, w]
    ring
  have hf1 : HasFDerivAt (fun y : E × StrongDual ℝ E ↦ f y.1)
      ((fderiv ℝ f z.1).comp (fst ℝ E (StrongDual ℝ E))) z :=
    hf.hasFDerivAt.comp z hasFDerivAt_fst
  have hΦ : HasFDerivAt (quadraticPhaseCharge g K f) _ z :=
    (hKw.sub hf1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      simp [quadraticPhaseCharge_apply, w])
  have hX : ω.hamiltonianVectorField (naturalHamiltonian g V) z = (v, δp) :=
    hamiltonianVectorField_naturalHamiltonian hsymm.self_of_nhds hnd hg hV
  rw [SymplecticForm.poissonBracket_eq_neg_fderiv, hX, hΦ.fderiv]
  have hdw : w' (v, δp) =
      -christoffelSecondKind g z.1 v v - (g z.1).inverse (fderiv ℝ V z.1) := by
    simp only [w', sub_apply, coe_comp, Function.comp_apply, coe_snd', flip_apply, coe_fst']
    refine hinv.injective ?_
    ext u
    have hδp : δp u = fderiv ℝ g z.1 u v v / 2 - fderiv ℝ V z.1 u :=
      fderiv_naturalLagrangian_fst hg hV v u
    simp only [map_sub, sub_apply, map_neg, neg_apply, hinv.self_apply_inverse,
      apply_christoffelSecondKind hnd, christoffelFirstKind_apply, hδp]
    ring
  simp only [sub_apply, add_apply, coe_comp, Function.comp_apply, flip_apply, coe_fst',
    hdw, map_sub, map_neg]
  have hsymK1 : K z.1 (christoffelSecondKind g z.1 v v) v =
      K z.1 v (christoffelSecondKind g z.1 v v) :=
    isSymm_toBilinForm_iff.1 hKsymm _ _
  have hsymK2 : K z.1 ((g z.1).inverse (fderiv ℝ V z.1)) v =
      K z.1 v ((g z.1).inverse (fderiv ℝ V z.1)) :=
    isSymm_toBilinForm_iff.1 hKsymm _ _
  rw [quadraticKillingResidual_eq_of_isSymm hKsymm, hsymK1, hsymK2]
  simp only [v]
  ring

/-- Vanishing of the Poisson bracket `{naturalHamiltonian g V, quadraticPhaseCharge g K f}` at
points `z = (q, p)` with `q ∈ U` under the Killing tensor and Killing potential pair
hypotheses. -/
theorem poissonBracket_naturalHamiltonian_quadraticPhaseCharge_eq_zero
    {g K : E → E →L[ℝ] E →L[ℝ] ℝ} {V f : E → ℝ} {U : Set E} {z : E × StrongDual ℝ E}
    (hz : z.1 ∈ U) (hsymm : ∀ᶠ y in 𝓝 z.1, (g y).toBilinForm.IsSymm)
    (hnd : (g z.1).toBilinForm.Nondegenerate) (hg : DifferentiableAt ℝ g z.1)
    (hV : DifferentiableAt ℝ V z.1) (hK : DifferentiableAt ℝ K z.1)
    (hf : DifferentiableAt ℝ f z.1) (hKill : IsQuadraticKillingTensorOn g K U)
    (hPair : IsKillingPotentialPairOn g K V f U) :
    (strongDualCotangentSymplecticForm (V := E)).poissonBracket
        (naturalHamiltonian g V) (quadraticPhaseCharge g K f) z = 0 := by
  obtain ⟨hKsymm, hKres⟩ := hKill z.1 hz
  rw [poissonBracket_naturalHamiltonian_quadraticPhaseCharge hsymm hnd hg hV hK hKsymm hf,
    hKres ((g z.1).inverse z.2), hPair z.1 hz ((g z.1).inverse z.2), sub_self, neg_zero]

/-- **First-integral conservation on the linear cotangent bundle.** Globally on
`E × StrongDual ℝ E`, if `K` is a quadratic Killing tensor and `(V, f)` is a Killing potential
pair, then `quadraticPhaseCharge g K f` is a `TauCeti.SmoothTwoForm.IsFirstIntegral` of
`naturalHamiltonian g V` for `strongDualCotangentSymplecticForm.constSmooth`. -/
theorem isFirstIntegral_naturalHamiltonian_quadraticPhaseCharge
    {g K : E → E →L[ℝ] E →L[ℝ] ℝ} {V f : E → ℝ}
    (hsymm : ∀ q : E, (g q).toBilinForm.IsSymm)
    (hnd : ∀ q : E, (g q).toBilinForm.Nondegenerate)
    (hg : Differentiable ℝ g) (hV : Differentiable ℝ V)
    (hK : Differentiable ℝ K) (hf : Differentiable ℝ f)
    (hKill : IsQuadraticKillingTensorOn g K Set.univ)
    (hPair : IsKillingPotentialPairOn g K V f Set.univ) :
    (strongDualCotangentSymplecticForm (V := E)).constSmooth.IsFirstIntegral
      (naturalHamiltonian g V) (quadraticPhaseCharge g K f) := by
  rw [SmoothTwoForm.isFirstIntegral_iff, SymplecticForm.poissonBracket_constSmooth]
  intro z
  rw [← SymplecticForm.neg_poissonBracket,
    poissonBracket_naturalHamiltonian_quadraticPhaseCharge_eq_zero (Set.mem_univ z.1)
      (Filter.Eventually.of_forall hsymm) (hnd z.1) (hg z.1) (hV z.1) (hK z.1) (hf z.1)
      hKill hPair, neg_zero]

end HamiltonianBridge

section Clairaut

/-- **Clairaut–Legendre envelope identity.** If `V` has derivative `R` at `ψ R`, `ψ` is
differentiable at `R`, and `f r = r * ψ r - V (ψ r)` near `R`, then `HasDerivAt f (ψ R) R` and
`V (deriv f R) = R * deriv f R - f R`. -/
theorem clairaut_legendre_solve {V ψ f : ℝ → ℝ} {R ψ' : ℝ}
    (hV : HasDerivAt V R (ψ R)) (hψ : HasDerivAt ψ ψ' R)
    (hf : ∀ᶠ r in 𝓝 R, f r = r * ψ r - V (ψ r)) :
    HasDerivAt f (ψ R) R ∧ V (deriv f R) = R * deriv f R - f R := by
  have hprod : HasDerivAt (fun r ↦ r * ψ r) (1 * ψ R + R * ψ') R :=
    (hasDerivAt_id R).mul hψ
  have hcomp : HasDerivAt (fun r ↦ V (ψ r)) (R * ψ') R := hV.comp R hψ
  have hdiff : HasDerivAt f (ψ R) R := by
    refine ((hprod.sub hcomp).congr_of_eventuallyEq hf).congr_deriv ?_
    ring
  refine ⟨hdiff, ?_⟩
  rw [hdiff.deriv, mem_of_mem_nhds hf]
  ring

/-- Global version of `clairaut_legendre_solve` for `f = fun r ↦ r * ψ r - V (ψ r)`. -/
theorem clairaut_legendre_solve_eq {V ψ : ℝ → ℝ} {R ψ' : ℝ}
    (hV : HasDerivAt V R (ψ R)) (hψ : HasDerivAt ψ ψ' R) :
    HasDerivAt (fun r ↦ r * ψ r - V (ψ r)) (ψ R) R ∧
      V (deriv (fun r ↦ r * ψ r - V (ψ r)) R) =
        R * deriv (fun r ↦ r * ψ r - V (ψ r)) R - (R * ψ R - V (ψ R)) :=
  clairaut_legendre_solve hV hψ (Filter.Eventually.of_forall fun _ ↦ rfl)

end Clairaut

section BaseCaseAndSharpness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Metric compatibility yields the trivial quadratic Killing tensor.** When `g` is symmetric
near every point of `U` and nondegenerate on `U`, `g` itself satisfies
`IsQuadraticKillingTensorOn g g U`. -/
theorem isQuadraticKillingTensorOn_metric [FiniteDimensional ℝ E]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E}
    (hsymm : ∀ q ∈ U, ∀ᶠ y in 𝓝 q, (g y).toBilinForm.IsSymm)
    (hnd : ∀ q ∈ U, (g q).toBilinForm.Nondegenerate) :
    IsQuadraticKillingTensorOn g g U := by
  intro q hq
  refine ⟨(hsymm q hq).self_of_nhds, fun v ↦ ?_⟩
  rw [quadraticKillingResidual_apply, covDerivBilin_apply,
    fderiv_apply_eq_christoffelSecondKind_add (hsymm q hq) (hnd q hq) v v v]
  ring

/-- The metric `K = g` paired with `f = fun q ↦ -(2 * V q)` forms a Killing potential pair
whenever `g` is symmetric and nondegenerate on `U` and `V` is differentiable on `U`. -/
theorem isKillingPotentialPairOn_metric [FiniteDimensional ℝ E]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {V : E → ℝ} {U : Set E}
    (hsymm : ∀ q ∈ U, (g q).toBilinForm.IsSymm)
    (hnd : ∀ q ∈ U, (g q).toBilinForm.Nondegenerate)
    (hV : ∀ q ∈ U, DifferentiableAt ℝ V q) :
    IsKillingPotentialPairOn g g V (fun q ↦ -(2 * V q)) U := by
  intro q hq v
  have hinv := isInvertible_of_separatingLeft (hnd q hq).1
  have hsym := isSymm_toBilinForm_iff.1 (hsymm q hq) v ((g q).inverse (fderiv ℝ V q))
  have hgV : g q ((g q).inverse (fderiv ℝ V q)) v = fderiv ℝ V q v :=
    congrArg (fun φ : E →L[ℝ] ℝ ↦ φ v) (hinv.self_apply_inverse (fderiv ℝ V q))
  have hf_eq : (fun y ↦ -(2 * V y)) = -(2 • V) := by
    ext y
    simp
  rw [hsym, hgV, hf_eq, fderiv_neg, fderiv_const_smul (hV q hq)]
  simp only [neg_apply, smul_apply]
  ring

/-- **Base case: energy conservation from quadratic Killing conservation.** Setting `K = g` and
`f = -2 V` in `quadraticCharge_eq_of_killing` recovers `g_q(v, v) + 2 V(q) = const` along any
Euler–Lagrange solution of `naturalLagrangian g V`. -/
theorem quadraticCharge_energy_conservation [FiniteDimensional ℝ E]
    {g : E → E →L[ℝ] E →L[ℝ] ℝ} {V : E → ℝ} {q v : ℝ → E} {I : Set ℝ} {U : Set E}
    (hI : IsPreconnected I)
    (hsymm : ∀ y ∈ U, ∀ᶠ z in 𝓝 y, (g z).toBilinForm.IsSymm)
    (hnd : ∀ y ∈ U, (g y).toBilinForm.Nondegenerate)
    (hg : ∀ r ∈ I, DifferentiableAt ℝ g (q r))
    (hV : ∀ y ∈ U, DifferentiableAt ℝ V y)
    (hq_mem : ∀ r ∈ I, q r ∈ U)
    (hEL : ∀ r ∈ I, IsTimeDepEulerLagrange (fun x : ℝ × E × E ↦ naturalLagrangian g V x.2) q v r)
    (hv : ∀ r ∈ I, DifferentiableAt ℝ v r)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    g (q s) (v s) (v s) + 2 * V (q s) = g (q t) (v t) (v t) + 2 * V (q t) := by
  have hf : ∀ r ∈ I, DifferentiableAt ℝ (fun y ↦ -(2 * V y)) (q r) := fun r hr ↦
    ((hV (q r) (hq_mem r hr)).const_mul 2).neg
  have hcons := quadraticCharge_eq_of_killing hI (fun r hr ↦ hsymm (q r) (hq_mem r hr))
    (fun r hr ↦ hnd (q r) (hq_mem r hr)) hg (fun r hr ↦ hV (q r) (hq_mem r hr)) hg hf hq_mem hEL
    hv (isQuadraticKillingTensorOn_metric hsymm hnd)
    (isKillingPotentialPairOn_metric (fun y hy ↦ (hsymm y hy).self_of_nhds) hnd hV) hs ht
  simp only [quadraticCharge_apply, sub_neg_eq_add] at hcons
  exact hcons

/-- **Sharpness counterexample for the factor of `2` in `IsKillingPotentialPairOn`.** For the
1D harmonic oscillator `g = 1`, `V(q) = q² / 2`, `K = 1`, and `f(q) = -V(q)`:
1. `q(t) = cos t`, `v(t) = -sin t` solves the Euler–Lagrange equations of `naturalLagrangian g V`;
2. `K` is a quadratic Killing tensor everywhere;
3. `K_q(v, g_q⁻¹ dV_q) + df_q(v) = 0` holds without the factor `2`;
4. yet `quadraticCharge K f` is not conserved between `t = 0` and `t = π / 2`. -/
theorem harmonic_oscillator_factor_two_sharpness :
    let g : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ
    let V : ℝ → ℝ := fun q ↦ q ^ 2 / 2
    let K : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.mul ℝ ℝ
    let f : ℝ → ℝ := fun q ↦ -V q
    (∀ t : ℝ, IsTimeDepEulerLagrange (fun x : ℝ × ℝ × ℝ ↦ naturalLagrangian g V x.2)
      Real.cos (fun s ↦ -Real.sin s) t) ∧
    IsQuadraticKillingTensorOn g K Set.univ ∧
    (∀ q v : ℝ, K q v ((g q).inverse (fderiv ℝ V q)) + fderiv ℝ f q v = 0) ∧
    quadraticCharge K f (Real.cos 0) (-Real.sin 0) ≠
      quadraticCharge K f (Real.cos (Real.pi / 2)) (-Real.sin (Real.pi / 2)) := by
  intro g V K f
  have hsymm : ∀ q : ℝ, (g q).toBilinForm.IsSymm := fun q ↦
    isSymm_toBilinForm_iff.2 fun u v ↦ by simp [g, mul_comm]
  have hnd : ∀ q : ℝ, (g q).toBilinForm.Nondegenerate := fun q ↦
    .ofSeparatingLeft fun u hu ↦ by simpa [g] using hu 1
  have hinv_apply : ∀ (q : ℝ) (φ : ℝ →L[ℝ] ℝ), (g q).inverse φ = φ 1 := fun q φ ↦ by
    have hinv := isInvertible_of_separatingLeft (hnd q).1
    have hmul : g q (φ 1) = φ := ContinuousLinearMap.ext fun w ↦ by
      have hw : φ w = w * φ 1 := by
        simpa [smul_eq_mul, mul_comm] using φ.map_smul w 1
      simpa [g, mul_comm] using hw.symm
    calc
      (g q).inverse φ = (g q).inverse (g q (φ 1)) := by rw [hmul]
      _ = φ 1 := hinv.inverse_apply_self (φ 1)
  have hVd : ∀ q : ℝ, HasDerivAt V q q := fun q ↦ by
    have hsq : V = fun x ↦ (x * x) / 2 := by
      ext x
      simp [V, sq]
    rw [hsq]
    simpa [two_mul] using ((hasDerivAt_id q).mul (hasDerivAt_id q)).div_const 2
  have hfderivV : ∀ q v : ℝ, fderiv ℝ V q v = q * v := fun q v ↦ by
    rw [(hVd q).hasFDerivAt.fderiv]
    simp [smul_eq_mul, mul_comm]
  have hfd : ∀ q : ℝ, HasDerivAt f (-q) q := fun q ↦ (hVd q).neg
  have hfderivf : ∀ q v : ℝ, fderiv ℝ f q v = -(q * v) := fun q v ↦ by
    rw [(hfd q).hasFDerivAt.fderiv]
    simp [smul_eq_mul, mul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have hq : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have hv : HasDerivAt (fun s ↦ -Real.sin s) (-Real.cos t) t := (Real.hasDerivAt_sin t).neg
    refine (isTimeDepEulerLagrange_naturalLagrangian_iff (g := g) (V := V)
      (Filter.Eventually.of_forall hsymm) (hnd (Real.cos t))
      (differentiableAt_const (ContinuousLinearMap.mul ℝ ℝ))
      (hVd (Real.cos t)).differentiableAt hq hv).2 ?_
    have hΓ : christoffelSecondKind g (Real.cos t) (-Real.sin t) (-Real.sin t) = 0 := by
      rw [christoffelSecondKind_apply, christoffelFirstKind_eq_of_differentiableAt
        (differentiableAt_const (ContinuousLinearMap.mul ℝ ℝ))]
      simp [g]
    rw [hΓ, hinv_apply (Real.cos t), hfderivV]
    ring
  · exact isQuadraticKillingTensorOn_metric (fun _ _ ↦ Filter.Eventually.of_forall hsymm)
      fun q _ ↦ hnd q
  · intro q v
    rw [hinv_apply q, hfderivV, hfderivf]
    simp only [K, ContinuousLinearMap.mul_apply']
    ring
  · simp only [quadraticCharge_apply, K, f, V, ContinuousLinearMap.mul_apply', Real.cos_zero,
      Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num

end BaseCaseAndSharpness

end Variational

end
