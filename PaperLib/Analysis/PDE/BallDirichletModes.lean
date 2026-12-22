/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import TauCeti.Analysis.PDE.Spectrum.Basic
public import TauCeti.RingTheory.MvPolynomial.Harmonic

import PaperLib.Analysis.MvPolynomial.FunkHecke
import Mathlib.Analysis.Analytic.Polynomial
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.MvPolynomial.Laplacian
import TauCeti.Analysis.MvPolynomial.Sphere
import TauCeti.Analysis.PDE.ClassicalSolution

/-!
# Dirichlet Laplacian Eigenmodes on Euclidean Balls

This module constructs smooth Dirichlet Laplacian eigenmodes on arbitrary Euclidean balls
`B_a(0) ⊂ ℝ^d` from the entire reduced real-order Bessel factor `Real.besselJOrderReduced` and
homogeneous harmonic polynomials in `MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ`, realizes them
in the weak Sobolev space `TauCeti.W1p0`, proves eigenspace multiplicity lower bounds, and
connects the three-dimensional modes to spherical coordinates and associated Legendre--Fourier
solid harmonics.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Real.besselJOrderReduced_ode`: the second-order entire differential equation
  `4 w φ''(w) + 4 (ν + 1) φ'(w) + φ(w) = 0` for `Real.besselJOrderReduced ν` and all `ν, w : ℝ`.
* `Real.openBallOpens`, `Real.ballHarmonicMode`, `Real.contDiff_ballHarmonicMode`:
  open Euclidean balls as `TopologicalSpace.Opens` and smooth harmonic-Bessel modes
  `x ↦ besselJOrderReduced (ℓ + (d - 2) / 2) (s ^ 2 * ‖x‖ ^ 2) * MvPolynomial.eval x.ofLp P`.
* `Laplacian.laplacian_ballHarmonicMode`: exact pointwise Helmholtz identity
  `Δ (Real.ballHarmonicMode ℓ s P) x = -(s ^ 2) * Real.ballHarmonicMode ℓ s P x` for every
  `P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ`.
* `Real.ballHarmonicMode_frontier_eq_zero`, `Real.exists_w1p0_ballHarmonicMode`,
  `Real.ballHarmonicModeW1p0LinearMap`, `Real.ballHarmonicModeW1p0LinearMap_injective`:
  Dirichlet boundary vanishing, weak `H¹₀(B_a(0))` realization as a canonical linear map, and
  injectivity on `MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ` for `1 ≤ d`.
* `Real.isDirichletEigenvalue_laplacian_openBall`,
  `Real.exists_ballDirichletEigenfunctions_linearIndependent`,
  `Real.exists_ballDirichletEigenfunctions_linearIndependent_three`:
  Dirichlet eigenvalues `(j_{ℓ + (d - 2)/2, m} / a)^2` for `2 ≤ d` and `m ≥ 1`, with multiplicity
  at least `Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ)` (`= 2 * ℓ + 1` in
  `d = 3`).
* `Real.ballHarmonicMode_spherical`, `Real.ballHarmonicMode_fin_three_spherical`,
  `Real.sphericalPoint3D`, `Real.solidHarmonicCos`, `Real.solidHarmonicSin`,
  `Real.solidHarmonicCos_mem_harmonicSubmodule`, `Real.solidHarmonicSin_mem_harmonicSubmodule`,
  `Real.eval_solidHarmonicCos_sphericalPoint3D`, `Real.eval_solidHarmonicSin_sphericalPoint3D`,
  `Real.ballHarmonicMode_solidHarmonicCos_sphericalPoint3D`,
  `Real.ballHarmonicMode_solidHarmonicSin_sphericalPoint3D`:
  general spherical-coordinate factorization and explicit 3D real solid harmonics connecting
  `Real.ballHarmonicMode` to `Real.assocLegendre` and azimuthal trigonometric factors.
* `Real.ballHarmonicMode_fin_three_zero_pi`,
  `Real.isDirichletEigenvalue_laplacian_openBall_three_pi_sq`,
  `Real.linearIndependent_ballHarmonicModeW1p0_coord_three`:
  explicit 3D non-vacuity witnesses (`ℓ = 0` radial ground mode with eigenvalue `π ^ 2`, and
  `ℓ = 1` coordinate-polynomial eigenmodes giving three linearly independent weak eigenfunctions).

## References

* Daniel Appelö, Jeffrey W. Banks, William D. Henshaw, Ngan Le, Donald W. Schwendeman,
  *EigenWave: An Optimal O(N) Method for Computing Eigenvalues and Eigenvectors by
  Time-Filtering the Wave Equation*, arXiv:2507.18282 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Nat Topology

namespace Real

/-! ### Reduced real-order Bessel differential equation -/

private lemma hasDerivAt_regZeroSingletonReal (b w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(y : ℂ) / 4)).re)
      (-(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 4) w := by
  have hq : HasDerivAt (fun y : ℝ ↦ -y / 4) (-1 / 4) w := by
    simpa [neg_div] using (hasDerivAt_id' w).neg.div_const 4
  refine (((Complex.hasDerivAt_regularizedHGFun_zero_singleton_ofReal_re b (-w / 4)).comp w hq
    ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      dsimp only [Function.comp_apply]; congr 2; push_cast; ring)).congr_deriv ?_
  rw [show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring]
  ring

/-- Entire second-order differential equation
`4 w φ''(w) + 4 (ν + 1) φ'(w) + φ(w) = 0` satisfied by `Real.besselJOrderReduced ν` for all
real orders `ν : ℝ` and all `w : ℝ`. -/
theorem besselJOrderReduced_ode (ν w : ℝ) :
    4 * w * deriv (deriv (besselJOrderReduced ν)) w +
      4 * (ν + 1) * deriv (besselJOrderReduced ν) w +
      besselJOrderReduced ν w = 0 := by
  set b : ℝ := ν + 1
  have hfun : (fun z : ℝ ↦ (Complex.regularizedHGFun 0 {(b : ℂ)} (-(z : ℂ) / 4)).re) =
      besselJOrderReduced ν := funext fun z ↦ by
    rw [besselJOrderReduced_def]; congr 2; simp [b]
  have hd1 (y : ℝ) : deriv (besselJOrderReduced ν) y =
      -(Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re / 4 :=
    (hfun ▸ hasDerivAt_regZeroSingletonReal b y).deriv
  have hd2 : HasDerivAt (deriv (besselJOrderReduced ν))
      ((Complex.regularizedHGFun 0 {((b + 2 : ℝ) : ℂ)} (-(w : ℂ) / 4)).re / 16) w :=
    (show deriv (besselJOrderReduced ν) = fun y : ℝ ↦
        (-(1 / 4 : ℝ)) * (Complex.regularizedHGFun 0 {((b + 1 : ℝ) : ℂ)} (-(y : ℂ) / 4)).re from
      funext fun y ↦ by rw [hd1]; ring) ▸
    ((hasDerivAt_regZeroSingletonReal (b + 1) w).const_mul (-(1 / 4 : ℝ))).congr_deriv
      (by rw [show b + 1 + 1 = b + 2 by ring]; ring)
  have hc := congrArg Complex.re
    (Complex.regularizedHGFun_zero_singleton_eq_mul_add_mul (b : ℂ) (-(w : ℂ) / 4))
  rw [Complex.add_re, Complex.re_ofReal_mul,
    show (-(w : ℂ) / 4) = ((-w / 4 : ℝ) : ℂ) by push_cast; ring, Complex.re_ofReal_mul,
    show (b : ℂ) + 1 = ((b + 1 : ℝ) : ℂ) by push_cast; ring,
    show (b : ℂ) + 2 = ((b + 2 : ℝ) : ℂ) by push_cast; ring,
    show ((-w / 4 : ℝ) : ℂ) = -(w : ℂ) / 4 by push_cast; ring] at hc
  rw [hd2.deriv, hd1 w, ← congrFun hfun w, hc]
  dsimp only [b]
  ring

/-! ### Open Euclidean balls and smooth harmonic-Bessel modes -/

/-- The open Euclidean ball `B_a(0) ⊂ ℝ^d` packaged as an element of `TopologicalSpace.Opens`. -/
@[expose] def openBallOpens (d : ℕ) (a : ℝ) : Opens (EuclideanSpace ℝ (Fin d)) :=
  ⟨Metric.ball 0 a, Metric.isOpen_ball⟩

/-- Unfolding formula for `Real.openBallOpens`. -/
lemma openBallOpens_def (d : ℕ) (a : ℝ) :
    openBallOpens d a = ⟨Metric.ball 0 a, Metric.isOpen_ball⟩ := rfl

/-- Membership characterization for `Real.openBallOpens`. -/
@[simp, grind =]
theorem mem_openBallOpens {d : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ openBallOpens d a ↔ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a := Iff.rfl

/-- Set coercion of `Real.openBallOpens`. -/
@[simp]
theorem coe_openBallOpens (d : ℕ) (a : ℝ) :
    (openBallOpens d a : Set (EuclideanSpace ℝ (Fin d))) = Metric.ball 0 a := rfl

/-- Smooth harmonic-Bessel eigenmode on `ℝ^d` associated to angular degree `ℓ`, radial frequency
`s`, and multivariate polynomial `P`. -/
@[expose] def ballHarmonicMode {d : ℕ} (ℓ : ℕ) (s : ℝ) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  besselJOrderReduced ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s ^ 2 * ‖x‖ ^ 2) *
    MvPolynomial.eval x.ofLp P

/-- Unfolding formula for `Real.ballHarmonicMode`. -/
lemma ballHarmonicMode_def {d : ℕ} (ℓ : ℕ) (s : ℝ) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballHarmonicMode ℓ s P x =
      besselJOrderReduced ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s ^ 2 * ‖x‖ ^ 2) *
        MvPolynomial.eval x.ofLp P := rfl

/-- Zero polynomial yields the zero harmonic-Bessel mode. -/
@[simp]
theorem ballHarmonicMode_zero {d : ℕ} (ℓ : ℕ) (s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballHarmonicMode ℓ s 0 x = 0 := by
  simp [ballHarmonicMode_def]

/-- Additivity of `Real.ballHarmonicMode` in the polynomial argument. -/
theorem ballHarmonicMode_add {d : ℕ} (ℓ : ℕ) (s : ℝ) (P Q : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballHarmonicMode ℓ s (P + Q) x =
      ballHarmonicMode ℓ s P x + ballHarmonicMode ℓ s Q x := by
  simp only [ballHarmonicMode_def, map_add, mul_add]

/-- Scalar homogeneity of `Real.ballHarmonicMode` in the polynomial argument. -/
theorem ballHarmonicMode_smul {d : ℕ} (ℓ : ℕ) (s c : ℝ) (P : MvPolynomial (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ballHarmonicMode ℓ s (c • P) x = c * ballHarmonicMode ℓ s P x := by
  simp only [ballHarmonicMode_def, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
  ring

private lemma contDiff_eval_euclidean {d : ℕ} (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval x.ofLp P) :=
  (AnalyticOnNhd.eval_continuousLinearMap
    (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap P).contDiff

private lemma contDiff_radial_bessel {d : ℕ} (ν s : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦
      besselJOrderReduced ν (s ^ 2 * ‖x‖ ^ 2)) := by
  have hnorm : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) := by
    simpa [real_inner_self_eq_norm_sq] using
      (contDiff_id (E := EuclideanSpace ℝ (Fin d))).inner ℝ contDiff_id
  exact (contDiff_besselJOrderReduced ν).comp (contDiff_const.mul hnorm)

/-- Global `C^∞` smoothness of `Real.ballHarmonicMode ℓ s P` on `ℝ^d`. -/
@[fun_prop]
theorem contDiff_ballHarmonicMode {d : ℕ} (ℓ : ℕ) (s : ℝ) (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (ballHarmonicMode ℓ s P) :=
  (contDiff_radial_bessel ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) s).mul (contDiff_eval_euclidean P)

end Real

/-! ### Euclidean Laplacian eigenvalue equation -/

namespace Laplacian

private lemma fderiv_eval_self_of_isHomogeneous {d ℓ : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.IsHomogeneous ℓ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x x =
      (ℓ : ℝ) * MvPolynomial.eval x.ofLp P := by
  have hp : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap P).contDiff
  have hdiff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x :=
    (hp.differentiable (by norm_num)) x
  have hline : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h1 : HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (t • x).ofLp P)
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x x) 1 := by
    have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P)
        (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x)
        ((1 : ℝ) • x) := by
      simpa [one_smul] using hdiff.hasFDerivAt
    exact hf.comp_hasDerivAt 1 hline
  have hfun : (fun t : ℝ ↦ MvPolynomial.eval (t • x).ofLp P) =
      fun t : ℝ ↦ t ^ ℓ * MvPolynomial.eval x.ofLp P := funext fun t ↦ by
    simpa [smul_eq_mul] using hP.eval_smul t x.ofLp
  have h2 : HasDerivAt (fun t : ℝ ↦ MvPolynomial.eval (t • x).ofLp P)
      ((ℓ : ℝ) * MvPolynomial.eval x.ofLp P) 1 := by
    rw [hfun]
    simpa using (hasDerivAt_pow ℓ (1 : ℝ)).mul_const (MvPolynomial.eval x.ofLp P)
  exact h1.unique h2

private lemma inner_gradient_radial_eval {d ℓ : ℕ} (ν s : ℝ) {P : MvPolynomial (Fin d) ℝ}
    (hP : P.IsHomogeneous ℓ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪gradient (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.besselJOrderReduced ν (s ^ 2 * ‖y‖ ^ 2)) x,
      gradient (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x⟫_ℝ =
      2 * s ^ 2 * (ℓ : ℝ) *
        deriv (Real.besselJOrderReduced ν) (s ^ 2 * ‖x‖ ^ 2) *
        MvPolynomial.eval x.ofLp P := by
  have hq : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ s ^ 2 * ‖y‖ ^ 2)
      ((2 * s ^ 2) • x) x := by
    have h := TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin d))
      (2 * s ^ 2) 0 x
    simpa [mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using h
  have hf : HasDerivAt (Real.besselJOrderReduced ν)
      (deriv (Real.besselJOrderReduced ν) (s ^ 2 * ‖x‖ ^ 2)) (s ^ 2 * ‖x‖ ^ 2) :=
    (Real.analyticAt_besselJOrderReduced ν _).differentiableAt.hasDerivAt
  have hgrad_g : gradient (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.besselJOrderReduced ν (s ^ 2 * ‖y‖ ^ 2)) x =
      (deriv (Real.besselJOrderReduced ν) (s ^ 2 * ‖x‖ ^ 2) * (2 * s ^ 2)) • x := by
    have hc := hf.comp_hasGradientAt (g := fun y : EuclideanSpace ℝ (Fin d) ↦ s ^ 2 * ‖y‖ ^ 2) hq
    simpa [Function.comp_def, smul_smul] using hc.gradient
  have hp : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap P).contDiff
  have hp_diff : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x :=
    (hp.differentiable (by norm_num)) x
  have hinner : ⟪x, gradient
      (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x⟫_ℝ =
      (ℓ : ℝ) * MvPolynomial.eval x.ofLp P := by
    have hdual := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L x)
      hp_diff.hasGradientAt.hasFDerivAt.fderiv
    rw [InnerProductSpace.toDual_apply_apply, real_inner_comm] at hdual
    rw [← hdual, fderiv_eval_self_of_isHomogeneous hP x]
  rw [hgrad_g, inner_smul_left, conj_trivial, hinner]
  ring

private lemma laplacian_radial_bessel {d : ℕ} (ν s : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.besselJOrderReduced ν (s ^ 2 * ‖y‖ ^ 2)) x =
      4 * s ^ 4 * ‖x‖ ^ 2 * deriv (deriv (Real.besselJOrderReduced ν)) (s ^ 2 * ‖x‖ ^ 2) +
        2 * (d : ℝ) * s ^ 2 * deriv (Real.besselJOrderReduced ν) (s ^ 2 * ‖x‖ ^ 2) := by
  let ρ : ℝ → ℝ := fun t ↦ Real.besselJOrderReduced ν (s ^ 2 * t)
  have hρ : ContDiff ℝ 2 ρ :=
    ((Real.contDiff_besselJOrderReduced ν).of_le (by norm_num)).comp
      (contDiff_const.mul contDiff_id)
  have hstep := hρ.contDiffAt.laplacian_comp_norm_sq (x := x)
  have hd1 (t : ℝ) : deriv ρ t = s ^ 2 * deriv (Real.besselJOrderReduced ν) (s ^ 2 * t) := by
    have hf : HasDerivAt (Real.besselJOrderReduced ν)
        (deriv (Real.besselJOrderReduced ν) (s ^ 2 * t)) (s ^ 2 * t) :=
      (Real.analyticAt_besselJOrderReduced ν _).differentiableAt.hasDerivAt
    have hmul : HasDerivAt (fun u : ℝ ↦ s ^ 2 * u) (s ^ 2) t := by
      simpa using (hasDerivAt_id t).const_mul (s ^ 2)
    simpa [ρ, Function.comp_def, mul_comm] using (hf.comp t hmul).deriv
  have hd2 : deriv (deriv ρ) (‖x‖ ^ 2) =
      s ^ 4 * deriv (deriv (Real.besselJOrderReduced ν)) (s ^ 2 * ‖x‖ ^ 2) := by
    have hfun : deriv ρ = fun t ↦ s ^ 2 * deriv (Real.besselJOrderReduced ν) (s ^ 2 * t) :=
      funext hd1
    have hf' : DifferentiableAt ℝ (deriv (Real.besselJOrderReduced ν)) (s ^ 2 * ‖x‖ ^ 2) :=
      (Real.analyticAt_besselJOrderReduced ν _).deriv.differentiableAt
    have hmul : HasDerivAt (fun u : ℝ ↦ s ^ 2 * u) (s ^ 2) (‖x‖ ^ 2) := by
      simpa using (hasDerivAt_id (‖x‖ ^ 2)).const_mul (s ^ 2)
    have hcomp := (hf'.hasDerivAt.comp (‖x‖ ^ 2) hmul).const_mul (s ^ 2)
    rw [hfun]
    simpa [Function.comp_def] using hcomp.deriv.trans (by ring)
  rw [show (fun y : EuclideanSpace ℝ (Fin d) ↦
        Real.besselJOrderReduced ν (s ^ 2 * ‖y‖ ^ 2)) = (fun y ↦ ρ (‖y‖ ^ 2)) from rfl,
    hstep, hd2, hd1 (‖x‖ ^ 2), finrank_euclideanSpace_fin]
  ring

/-- Pointwise Helmholtz equation `Δ u = -s^2 u` for every harmonic-Bessel mode
`Real.ballHarmonicMode ℓ s P` with `P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ`. -/
theorem laplacian_ballHarmonicMode {d : ℕ} {ℓ : ℕ} (s : ℝ)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Laplacian.laplacian (Real.ballHarmonicMode ℓ s P) x =
      -(s ^ 2) * Real.ballHarmonicMode ℓ s P x := by
  set ν : ℝ := (ℓ : ℝ) + ((d : ℝ) - 2) / 2
  obtain ⟨hHom, hΔP⟩ := MvPolynomial.mem_harmonicSubmodule_iff.1 hP
  have hg : ContDiffAt ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.besselJOrderReduced ν (s ^ 2 * ‖y‖ ^ 2)) x := by
    have hnorm : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖ ^ 2) := by
      simpa [real_inner_self_eq_norm_sq] using
        (contDiff_id (E := EuclideanSpace ℝ (Fin d)) (n := (2 : ℕ∞))).inner ℝ contDiff_id
    exact (((Real.contDiff_besselJOrderReduced ν).of_le (by norm_num)).comp
      (contDiff_const.mul hnorm)).contDiffAt
  have hp_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) :=
    (AnalyticOnNhd.eval_continuousLinearMap
      (EuclideanSpace.equiv (Fin d) ℝ).toContinuousLinearMap P).contDiff
  have hp : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x := hp_cd.contDiffAt
  have hmul := hg.laplacian_fun_mul hp
  have hΔp : Laplacian.laplacian
      (fun y : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval y.ofLp P) x = 0 := by
    rw [congrFun (MvPolynomial.laplacian_eval_euclidean P) x, hΔP, map_zero]
  have hode := Real.besselJOrderReduced_ode ν (s ^ 2 * ‖x‖ ^ 2)
  have hmode : Real.ballHarmonicMode ℓ s P = fun y ↦
      Real.besselJOrderReduced ν (s ^ 2 * ‖y‖ ^ 2) * MvPolynomial.eval y.ofLp P := rfl
  rw [hmode, hmul, hΔp, mul_zero, zero_add,
    inner_gradient_radial_eval ν s hHom x, laplacian_radial_bessel ν s x]
  have hcoeff : 4 * (ν + 1) = 4 * (ℓ : ℝ) + 2 * (d : ℝ) := by dsimp only [ν]; ring
  rw [hcoeff] at hode
  linear_combination s ^ 2 * MvPolynomial.eval x.ofLp P * hode

end Laplacian

/-! ### Boundary vanishing, weak `H¹₀` realization, and Dirichlet multiplicity -/

namespace Real

/-- Boundary vanishing on `∂ B_a(0)` from vanishing of the reduced Bessel factor. -/
theorem ballHarmonicMode_frontier_eq_zero_of_reduced {d ℓ : ℕ} {s a : ℝ}
    (hz : besselJOrderReduced ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s ^ 2 * a ^ 2) = 0)
    (P : MvPolynomial (Fin d) ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a)) :
    ballHarmonicMode ℓ s P x = 0 := by
  have hnorm : ‖x‖ = a := by
    simpa [mem_sphere_zero_iff_norm] using Metric.frontier_ball_subset_sphere hx
  rw [ballHarmonicMode_def, hnorm, hz, zero_mul]

/-- Boundary vanishing on `∂ B_a(0)` when `J_{ℓ + (d - 2)/2}(s a) = 0` with `a > 0` and
`s > 0`. -/
theorem ballHarmonicMode_frontier_eq_zero {d ℓ : ℕ} {s a : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hz : besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * a) = 0) (P : MvPolynomial (Fin d) ℝ)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ frontier (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a)) :
    ballHarmonicMode ℓ s P x = 0 := by
  set ν : ℝ := (ℓ : ℝ) + ((d : ℝ) - 2) / 2
  have hfac := besselJ_eq_rpow_mul_besselJOrderReduced ν (s * a)
  rw [hz] at hfac
  have hpos : (0 : ℝ) < (s * a / 2) ^ ν := rpow_pos_of_pos (half_pos (mul_pos hs ha)) ν
  have hred : besselJOrderReduced ν (s ^ 2 * a ^ 2) = 0 := by
    have h0 : besselJOrderReduced ν ((s * a) ^ 2) = 0 :=
      (mul_eq_zero.mp hfac.symm).resolve_left hpos.ne'
    simpa [mul_pow] using h0
  exact ballHarmonicMode_frontier_eq_zero_of_reduced hred P hx

/-- Weak `H¹₀(B_a(0))` realization of a harmonic-Bessel mode satisfying the Dirichlet condition
`J_{ℓ + (d - 2)/2}(s a) = 0` (`a > 0`, `s > 0`). -/
theorem exists_w1p0_ballHarmonicMode {d ℓ : ℕ} {s a : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hz : besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * a) = 0)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) :
    ∃ u : TauCeti.W1p0 volume (openBallOpens d a) 2,
      TauCeti.W1p.value (u : TauCeti.W1p volume (openBallOpens d a) 2)
          =ᵐ[volume.restrict (openBallOpens d a : Set (EuclideanSpace ℝ (Fin d)))]
        ballHarmonicMode ℓ s P ∧
      ∀ v : TauCeti.W1p0 volume (openBallOpens d a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u : TauCeti.W1p volume (openBallOpens d a) 2)
            (v : TauCeti.W1p volume (openBallOpens d a) 2) =
          s ^ 2 * ⟪TauCeti.W1p.value (u : TauCeti.W1p volume (openBallOpens d a) 2),
            TauCeti.W1p.value (v : TauCeti.W1p volume (openBallOpens d a) 2)⟫_ℝ :=
  TauCeti.PDE.exists_value_ae_eq_and_energyFormH1_eq_of_laplacian_eq (mu := volume)
    Metric.isBounded_ball ((contDiff_ballHarmonicMode ℓ s P).of_le (by norm_num)).contDiffOn
    (contDiff_ballHarmonicMode ℓ s P).continuous.continuousOn
    (fun _ hx ↦ ballHarmonicMode_frontier_eq_zero ha hs hz P hx)
    (fun x _ ↦ Laplacian.laplacian_ballHarmonicMode s hP x)

private def ballHarmonicModeW1p0Fun {d : ℕ} (ℓ : ℕ) {s a : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hz : besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * a) = 0)
    (P : MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) :
    TauCeti.W1p0 volume (openBallOpens d a) 2 :=
  (exists_w1p0_ballHarmonicMode ha hs hz P.property).choose

private lemma ballHarmonicModeW1p0Fun_value_ae_eq {d : ℕ} (ℓ : ℕ) {s a : ℝ}
    (ha : 0 < a) (hs : 0 < s)
    (hz : besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * a) = 0)
    (P : MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) :
    TauCeti.W1p.value ((ballHarmonicModeW1p0Fun ℓ ha hs hz P :
        TauCeti.W1p0 volume (openBallOpens d a) 2) :
        TauCeti.W1p volume (openBallOpens d a) 2)
      =ᵐ[volume.restrict (openBallOpens d a : Set (EuclideanSpace ℝ (Fin d)))]
    ballHarmonicMode ℓ s P.val :=
  (exists_w1p0_ballHarmonicMode ha hs hz P.property).choose_spec.1

private lemma ballHarmonicModeW1p0Fun_add {d : ℕ} (ℓ : ℕ) {s a : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hz : besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * a) = 0)
    (P Q : MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) :
    ballHarmonicModeW1p0Fun ℓ ha hs hz (P + Q) =
      ballHarmonicModeW1p0Fun ℓ ha hs hz P + ballHarmonicModeW1p0Fun ℓ ha hs hz Q := by
  apply Subtype.ext
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  rw [Submodule.coe_add]
  filter_upwards [ballHarmonicModeW1p0Fun_value_ae_eq ℓ ha hs hz (P + Q),
    ballHarmonicModeW1p0Fun_value_ae_eq ℓ ha hs hz P,
    ballHarmonicModeW1p0Fun_value_ae_eq ℓ ha hs hz Q,
    TauCeti.W1p.value_add_ae
      ((ballHarmonicModeW1p0Fun ℓ ha hs hz P : TauCeti.W1p0 volume (openBallOpens d a) 2) :
        TauCeti.W1p volume (openBallOpens d a) 2)
      ((ballHarmonicModeW1p0Fun ℓ ha hs hz Q : TauCeti.W1p0 volume (openBallOpens d a) 2) :
        TauCeti.W1p volume (openBallOpens d a) 2)] with x h1 h2 h3 h4
  change _ = _ at h1 h2 h3 h4
  rw [h1, h4, Pi.add_apply, h2, h3]
  exact ballHarmonicMode_add ℓ s P.val Q.val x

private lemma ballHarmonicModeW1p0Fun_smul {d : ℕ} (ℓ : ℕ) {s a : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hz : besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * a) = 0)
    (c : ℝ) (P : MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) :
    ballHarmonicModeW1p0Fun ℓ ha hs hz (c • P) =
      c • ballHarmonicModeW1p0Fun ℓ ha hs hz P := by
  apply Subtype.ext
  apply TauCeti.W1p.ext_value
  apply Lp.ext
  rw [Submodule.coe_smul]
  filter_upwards [ballHarmonicModeW1p0Fun_value_ae_eq ℓ ha hs hz (c • P),
    ballHarmonicModeW1p0Fun_value_ae_eq ℓ ha hs hz P,
    TauCeti.W1p.value_smul_ae c
      ((ballHarmonicModeW1p0Fun ℓ ha hs hz P : TauCeti.W1p0 volume (openBallOpens d a) 2) :
        TauCeti.W1p volume (openBallOpens d a) 2)] with x h1 h2 h3
  change _ = _ at h1 h2 h3
  rw [h1, h3, Pi.smul_apply, smul_eq_mul, h2]
  exact ballHarmonicMode_smul ℓ s c P.val x

/-- Canonical linear embedding of degree-`ℓ` harmonic polynomials into weak Dirichlet Laplacian
eigenfunctions in `H¹₀(B_a(0))` for eigenvalue `s ^ 2`. -/
def ballHarmonicModeW1p0LinearMap {d : ℕ} (ℓ : ℕ) {s a : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hz : besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * a) = 0) :
    MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ →ₗ[ℝ]
      TauCeti.W1p0 volume (openBallOpens d a) 2 where
  toFun := ballHarmonicModeW1p0Fun ℓ ha hs hz
  map_add' := ballHarmonicModeW1p0Fun_add ℓ ha hs hz
  map_smul' := ballHarmonicModeW1p0Fun_smul ℓ ha hs hz

/-- The `L²` value of `Real.ballHarmonicModeW1p0LinearMap` agrees almost everywhere on `B_a(0)`
with the smooth function `Real.ballHarmonicMode ℓ s P`. -/
theorem ballHarmonicModeW1p0LinearMap_value_ae_eq {d : ℕ} (ℓ : ℕ) {s a : ℝ}
    (ha : 0 < a) (hs : 0 < s)
    (hz : besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * a) = 0)
    (P : MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) :
    TauCeti.W1p.value ((ballHarmonicModeW1p0LinearMap ℓ ha hs hz P :
        TauCeti.W1p0 volume (openBallOpens d a) 2) :
        TauCeti.W1p volume (openBallOpens d a) 2)
      =ᵐ[volume.restrict (openBallOpens d a : Set (EuclideanSpace ℝ (Fin d)))]
    ballHarmonicMode ℓ s P.val :=
  (exists_w1p0_ballHarmonicMode ha hs hz P.property).choose_spec.1

/-- Every element in the range of `Real.ballHarmonicModeW1p0LinearMap` solves the weak Dirichlet
eigenvalue equation on `B_a(0)` with eigenvalue `s ^ 2`. -/
theorem energyFormH1_ballHarmonicModeW1p0LinearMap {d : ℕ} (ℓ : ℕ) {s a : ℝ}
    (ha : 0 < a) (hs : 0 < s)
    (hz : besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * a) = 0)
    (P : MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ)
    (v : TauCeti.W1p0 volume (openBallOpens d a) 2) :
    TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
        ((ballHarmonicModeW1p0LinearMap ℓ ha hs hz P :
          TauCeti.W1p0 volume (openBallOpens d a) 2) :
          TauCeti.W1p volume (openBallOpens d a) 2)
        (v : TauCeti.W1p volume (openBallOpens d a) 2) =
      s ^ 2 * ⟪TauCeti.W1p.value ((ballHarmonicModeW1p0LinearMap ℓ ha hs hz P :
          TauCeti.W1p0 volume (openBallOpens d a) 2) :
          TauCeti.W1p volume (openBallOpens d a) 2),
        TauCeti.W1p.value (v : TauCeti.W1p volume (openBallOpens d a) 2)⟫_ℝ :=
  (exists_w1p0_ballHarmonicMode ha hs hz P.property).choose_spec.2 v

private lemma eq_zero_of_ballHarmonicMode_eq_zero_on_ball {d ℓ : ℕ} (hd : 1 ≤ d) {s a : ℝ}
    (ha : 0 < a) {P : MvPolynomial (Fin d) ℝ} (hHom : P.IsHomogeneous ℓ)
    (hball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a,
      ballHarmonicMode ℓ s P x = 0) :
    P = 0 := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  set ν : ℝ := (ℓ : ℝ) + ((d : ℝ) - 2) / 2
  have hν_pos : 0 < ν + 1 := by
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [ν]; linarith
  have hred0 : besselJOrderReduced ν 0 ≠ 0 := by
    rw [besselJOrderReduced_zero]
    exact inv_ne_zero (Gamma_pos_of_pos hν_pos).ne'
  have hev : ∀ᶠ x in 𝓝 (0 : EuclideanSpace ℝ (Fin d)),
      besselJOrderReduced ν (s ^ 2 * ‖x‖ ^ 2) ≠ 0 :=
    (contDiff_radial_bessel ν s).continuous.continuousAt.eventually_ne (by simpa using hred0)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.1 hev
  set r : ℝ := min (a / 2) (δ / 2)
  have hr_pos : 0 < r := lt_min (half_pos ha) (half_pos hδ_pos)
  have hsph : MvPolynomial.sphereEval P = 0 := by
    ext u
    have hru_norm : ‖r • (u : EuclideanSpace ℝ (Fin d))‖ = r := by
      rw [norm_smul, norm_of_nonneg hr_pos.le, mem_sphere_zero_iff_norm.1 u.property, mul_one]
    have hru_ball : r • (u : EuclideanSpace ℝ (Fin d)) ∈
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a := by
      rw [Metric.mem_ball, dist_zero_right, hru_norm]
      exact (min_le_left _ _).trans_lt (half_lt_self ha)
    have hru_δ : dist (r • (u : EuclideanSpace ℝ (Fin d))) 0 < δ := by
      rw [dist_zero_right, hru_norm]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    have hmode0 := hball _ hru_ball
    rw [ballHarmonicMode_def] at hmode0
    have heval0 : MvPolynomial.eval (r • (u : EuclideanSpace ℝ (Fin d))).ofLp P = 0 :=
      (mul_eq_zero.mp hmode0).resolve_left (hδ hru_δ)
    have hscale := hHom.eval_smul r (fun i ↦ (u : EuclideanSpace ℝ (Fin d)) i)
    have hprod0 : r ^ ℓ * MvPolynomial.eval (fun i ↦ (u : EuclideanSpace ℝ (Fin d)) i) P = 0 := by
      simpa [smul_eq_mul] using hscale.symm.trans heval0
    simpa [MvPolynomial.sphereEval_apply] using
      (mul_eq_zero.mp hprod0).resolve_left (pow_ne_zero ℓ hr_pos.ne')
  exact hHom.eq_zero_of_sphereEval_eq_zero hsph

/-- Injectivity of `Real.ballHarmonicModeW1p0LinearMap` for every dimension `d ≥ 1`. -/
theorem ballHarmonicModeW1p0LinearMap_injective {d : ℕ} (hd : 1 ≤ d) (ℓ : ℕ) {s a : ℝ}
    (ha : 0 < a) (hs : 0 < s)
    (hz : besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * a) = 0) :
    Function.Injective (ballHarmonicModeW1p0LinearMap ℓ ha hs hz) := by
  rw [injective_iff_map_eq_zero]
  intro P hP0
  have hval0 : TauCeti.W1p.value ((ballHarmonicModeW1p0LinearMap ℓ ha hs hz P :
      TauCeti.W1p0 volume (openBallOpens d a) 2) :
      TauCeti.W1p volume (openBallOpens d a) 2) = 0 := by
    rw [hP0, Submodule.coe_zero, map_zero]
  have hae : ballHarmonicMode ℓ s P.val
      =ᵐ[volume.restrict (openBallOpens d a : Set (EuclideanSpace ℝ (Fin d)))]
      (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [ballHarmonicModeW1p0LinearMap_value_ae_eq ℓ ha hs hz P,
      Lp.coeFn_zero ℝ 2 (volume.restrict (openBallOpens d a : Set (EuclideanSpace ℝ (Fin d))))]
      with x h1 h2
    rw [← h1, hval0, h2]; rfl
  have hball : ∀ x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) a,
      ballHarmonicMode ℓ s P.val x = 0 := fun x hx ↦
    Measure.eqOn_open_of_ae_eq (μ := volume) hae (openBallOpens d a).isOpen
      (contDiff_ballHarmonicMode ℓ s P.val).continuous.continuousOn continuousOn_const hx
  exact Subtype.ext (eq_zero_of_ballHarmonicMode_eq_zero_on_ball hd ha
    (MvPolynomial.mem_harmonicSubmodule_iff.1 P.property).1 hball)

/-- For every dimension `d ≥ 2`, angular degree `ℓ`, radial index `m ≥ 1`, and radius `a > 0`,
`(j_{ℓ + (d - 2)/2, m} / a)^2` is a Dirichlet eigenvalue of `-Δ` on the open ball
`B_a(0) ⊂ ℝ^d`. -/
theorem isDirichletEigenvalue_laplacian_openBall {d : ℕ} (hd : 2 ≤ d) (ℓ : ℕ)
    {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    TauCeti.PDE.IsDirichletEigenvalue volume (openBallOpens d a) (fun _ ↦ 1) 0 0
      ((besselJOrderZero ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) m / a) ^ 2) := by
  set ν : ℝ := (ℓ : ℝ) + ((d : ℝ) - 2) / 2
  have hν : -1 < ν := by
    have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [ν]; linarith
  have hs : 0 < besselJOrderZero ν m / a := div_pos (besselJOrderZero_pos hν hm) ha
  have hz : besselJ ν (besselJOrderZero ν m / a * a) = 0 := by
    rw [div_mul_cancel₀ _ ha.ne']; exact besselJ_besselJOrderZero hν hm
  have : Nontrivial (MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ) :=
    Module.nontrivial_of_finrank_pos
      (MvPolynomial.finrank_harmonicSubmodule_pos (by simpa using hd) ℓ)
  obtain ⟨P, hP_ne⟩ := exists_ne (0 : MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ)
  let L := ballHarmonicModeW1p0LinearMap ℓ ha hs hz
  have hu_ne : L P ≠ 0 := fun h0 ↦ hP_ne
    (ballHarmonicModeW1p0LinearMap_injective (by omega) ℓ ha hs hz (h0.trans (map_zero L).symm))
  exact (TauCeti.PDE.isDirichletEigenvalue_iff _).2
    ⟨L P, hu_ne, fun v ↦ energyFormH1_ballHarmonicModeW1p0LinearMap ℓ ha hs hz P v⟩

/-- General multiplicity lower bound on `B_a(0) ⊂ ℝ^d` (`d ≥ 1`): there exist
`finrank ℝ (harmonicSubmodule (Fin d) ℝ ℓ)` linearly independent weak Dirichlet eigenfunctions
in `H¹₀(B_a(0))` for eigenvalue `(j_{ℓ + (d - 2)/2, m} / a)^2`. -/
theorem exists_ballDirichletEigenfunctions_linearIndependent {d : ℕ} (hd : 1 ≤ d) (ℓ : ℕ)
    {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    ∃ u : Fin (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ)) →
        TauCeti.W1p0 volume (openBallOpens d a) 2,
      LinearIndependent ℝ u ∧
      ∀ i, ∀ v : TauCeti.W1p0 volume (openBallOpens d a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u i : TauCeti.W1p volume (openBallOpens d a) 2)
            (v : TauCeti.W1p volume (openBallOpens d a) 2) =
          (besselJOrderZero ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) m / a) ^ 2 *
            ⟪TauCeti.W1p.value (u i : TauCeti.W1p volume (openBallOpens d a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (openBallOpens d a) 2)⟫_ℝ := by
  set ν : ℝ := (ℓ : ℝ) + ((d : ℝ) - 2) / 2
  have hν : -1 < ν := by
    have hd' : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    dsimp only [ν]; linarith
  have hs : 0 < besselJOrderZero ν m / a := div_pos (besselJOrderZero_pos hν hm) ha
  have hz : besselJ ν (besselJOrderZero ν m / a * a) = 0 := by
    rw [div_mul_cancel₀ _ ha.ne']; exact besselJ_besselJOrderZero hν hm
  let b := Module.finBasis ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ)
  let L := ballHarmonicModeW1p0LinearMap ℓ ha hs hz
  refine ⟨fun i ↦ L (b i), ?_, fun i v ↦
    energyFormH1_ballHarmonicModeW1p0LinearMap ℓ ha hs hz (b i) v⟩
  exact b.linearIndependent.map' L (LinearMap.ker_eq_bot.2
    (ballHarmonicModeW1p0LinearMap_injective hd ℓ ha hs hz))

/-- **Three-dimensional multiplicity `≥ 2 ℓ + 1`**: on any open ball `B_a(0) ⊂ ℝ³`, for every
angular degree `ℓ : ℕ` and radial index `m ≥ 1`, there exist `2 * ℓ + 1` linearly independent
weak Dirichlet Laplacian eigenfunctions in `H¹₀(B_a(0))` for eigenvalue
`(j_{ℓ + 1/2, m} / a)^2`. -/
theorem exists_ballDirichletEigenfunctions_linearIndependent_three (ℓ : ℕ)
    {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 < a) :
    ∃ u : Fin (2 * ℓ + 1) → TauCeti.W1p0 volume (openBallOpens 3 a) 2,
      LinearIndependent ℝ u ∧
      ∀ i : Fin (2 * ℓ + 1), ∀ v : TauCeti.W1p0 volume (openBallOpens 3 a) 2,
        TauCeti.PDE.energyFormH1 (fun _ ↦ 1) 0 0
            (u i : TauCeti.W1p volume (openBallOpens 3 a) 2)
            (v : TauCeti.W1p volume (openBallOpens 3 a) 2) =
          (besselJOrderZero ((ℓ : ℝ) + 1 / 2) m / a) ^ 2 *
            ⟪TauCeti.W1p.value (u i : TauCeti.W1p volume (openBallOpens 3 a) 2),
              TauCeti.W1p.value (v : TauCeti.W1p volume (openBallOpens 3 a) 2)⟫_ℝ := by
  obtain ⟨u, hlin, heq⟩ :=
    exists_ballDirichletEigenfunctions_linearIndependent (d := 3) (by omega) ℓ hm ha
  let e : Fin (2 * ℓ + 1) ≃
      Fin (Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ)) :=
    finCongr (MvPolynomial.finrank_harmonicSubmodule_fin_three ℓ).symm
  refine ⟨u ∘ e, hlin.comp e e.injective, fun i v ↦ ?_⟩
  have h3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
  simpa only [Function.comp_apply, h3] using heq (e i) v

/-! ### Spherical coordinates and 3D associated Legendre--Fourier solid harmonics -/

/-- General `d`-dimensional radial--angular factorization of `Real.ballHarmonicMode` away from the
origin (`s > 0`, `x ≠ 0`). -/
theorem ballHarmonicMode_spherical {d ℓ : ℕ} {s : ℝ} (hs : 0 < s)
    {P : MvPolynomial (Fin d) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin d) ℝ ℓ)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ballHarmonicMode ℓ s P x =
      (s / 2) ^ (-((ℓ : ℝ) + ((d : ℝ) - 2) / 2)) * ‖x‖ ^ (-(((d : ℝ) - 2) / 2)) *
        besselJ ((ℓ : ℝ) + ((d : ℝ) - 2) / 2) (s * ‖x‖) *
        MvPolynomial.eval ((‖x‖⁻¹ • x).ofLp) P := by
  set ν : ℝ := (ℓ : ℝ) + ((d : ℝ) - 2) / 2
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs2 : 0 < s / 2 := half_pos hs
  have hhom := (MvPolynomial.mem_harmonicSubmodule_iff.1 hP).1
  have heval : MvPolynomial.eval x.ofLp P =
      ‖x‖ ^ ℓ * MvPolynomial.eval ((‖x‖⁻¹ • x).ofLp) P := by
    have hsm := hhom.eval_smul ‖x‖ ((‖x‖⁻¹ • x).ofLp)
    have hx_eq : ‖x‖ • (‖x‖⁻¹ • x).ofLp = x.ofLp := by
      ext i; simp [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ hnx.ne']
    rw [← hx_eq]
    simpa [smul_eq_mul] using hsm
  have hbes := besselJ_eq_rpow_mul_besselJOrderReduced ν (s * ‖x‖)
  rw [show s * ‖x‖ / 2 = (s / 2) * ‖x‖ by ring, mul_rpow hs2.le hnx.le, mul_pow] at hbes
  rw [ballHarmonicMode_def, heval, hbes]
  have hs_cancel : (s / 2) ^ (-ν) * (s / 2) ^ ν = 1 := by
    rw [← rpow_add hs2, neg_add_cancel, rpow_zero]
  have hx_pow : ‖x‖ ^ (-(((d : ℝ) - 2) / 2)) * ‖x‖ ^ ν = ‖x‖ ^ ℓ := by
    rw [← rpow_add hnx, show -(((d : ℝ) - 2) / 2) + ν = (ℓ : ℝ) by dsimp only [ν]; ring,
      rpow_natCast]
  calc
    besselJOrderReduced ν (s ^ 2 * ‖x‖ ^ 2) *
        (‖x‖ ^ ℓ * MvPolynomial.eval (‖x‖⁻¹ • x).ofLp P)
      = 1 * ‖x‖ ^ ℓ * besselJOrderReduced ν (s ^ 2 * ‖x‖ ^ 2) *
          MvPolynomial.eval (‖x‖⁻¹ • x).ofLp P := by ring
    _ = ((s / 2) ^ (-ν) * (s / 2) ^ ν) * (‖x‖ ^ (-(((d : ℝ) - 2) / 2)) * ‖x‖ ^ ν) *
          besselJOrderReduced ν (s ^ 2 * ‖x‖ ^ 2) *
          MvPolynomial.eval (‖x‖⁻¹ • x).ofLp P := by rw [hs_cancel, hx_pow]
    _ = (s / 2) ^ (-ν) * ‖x‖ ^ (-(((d : ℝ) - 2) / 2)) *
          ((s / 2) ^ ν * ‖x‖ ^ ν * besselJOrderReduced ν (s ^ 2 * ‖x‖ ^ 2)) *
          MvPolynomial.eval (‖x‖⁻¹ • x).ofLp P := by ring

/-- Three-dimensional radial--angular factorization of `Real.ballHarmonicMode` away from the
origin (`s > 0`, `x ≠ 0`). -/
theorem ballHarmonicMode_fin_three_spherical {ℓ : ℕ} {s : ℝ} (hs : 0 < s)
    {P : MvPolynomial (Fin 3) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ballHarmonicMode ℓ s P x =
      (s / 2) ^ (-((ℓ : ℝ) + 1 / 2)) * ‖x‖ ^ (-(1 / 2 : ℝ)) *
        besselJ ((ℓ : ℝ) + 1 / 2) (s * ‖x‖) *
        MvPolynomial.eval ((‖x‖⁻¹ • x).ofLp) P := by
  have h := ballHarmonicMode_spherical hs hP hx
  have h3 : ((3 : ℕ) : ℝ) - 2 = 1 := by norm_num
  simpa only [h3] using h

/-- Standard spherical-coordinate point `(r sin ϕ cos θ, r sin ϕ sin θ, r cos ϕ)` in `ℝ³`. -/
@[expose] def sphericalPoint3D (r ϕ θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![r * sin ϕ * cos θ, r * sin ϕ * sin θ, r * cos ϕ]

/-- Unfolding formula for `Real.sphericalPoint3D`. -/
lemma sphericalPoint3D_def (r ϕ θ : ℝ) :
    sphericalPoint3D r ϕ θ =
      WithLp.toLp 2 ![r * sin ϕ * cos θ, r * sin ϕ * sin θ, r * cos ϕ] := rfl

/-- Euclidean norm of `Real.sphericalPoint3D r ϕ θ` equals `|r|`. -/
theorem norm_sphericalPoint3D (r ϕ θ : ℝ) : ‖sphericalPoint3D r ϕ θ‖ = |r| := by
  have hsq : ‖sphericalPoint3D r ϕ θ‖ ^ 2 = r ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [sphericalPoint3D_def, Fin.sum_univ_three, PiLp.toLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
    have h1 := sin_sq_add_cos_sq θ
    have h2 := sin_sq_add_cos_sq ϕ
    nlinarith [sq_nonneg (r * sin ϕ), sq_nonneg r]
  have habs : ‖sphericalPoint3D r ϕ θ‖ = √(r ^ 2) := by
    rw [← hsq, sqrt_sq (norm_nonneg _)]
  rw [habs, sqrt_sq_eq_abs]

private lemma isHomogeneous_of_eq {σ : Type*} {p : MvPolynomial σ ℝ} {m n : ℕ}
    (hp : p.IsHomogeneous m) (h : m = n) : p.IsHomogeneous n := h ▸ hp

private def horizHarmonicPair : ℕ → MvPolynomial (Fin 3) ℝ × MvPolynomial (Fin 3) ℝ
  | 0 => (1, 0)
  | m + 1 =>
    let p := horizHarmonicPair m
    (MvPolynomial.X 0 * p.1 - MvPolynomial.X 1 * p.2,
     MvPolynomial.X 1 * p.1 + MvPolynomial.X 0 * p.2)

private lemma horizHarmonicPair_isHomogeneous (m : ℕ) :
    (horizHarmonicPair m).1.IsHomogeneous m ∧ (horizHarmonicPair m).2.IsHomogeneous m := by
  induction m with
  | zero => exact ⟨MvPolynomial.isHomogeneous_one _ _, MvPolynomial.isHomogeneous_zero _ _ _⟩
  | succ m ih =>
    simp only [horizHarmonicPair]
    have hX0 : (MvPolynomial.X 0 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ _
    have hX1 : (MvPolynomial.X 1 : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
      MvPolynomial.isHomogeneous_X _ _
    exact ⟨isHomogeneous_of_eq ((hX0.mul ih.1).sub (hX1.mul ih.2)) (Nat.add_comm 1 m),
      isHomogeneous_of_eq ((hX1.mul ih.1).add (hX0.mul ih.2)) (Nat.add_comm 1 m)⟩

private lemma horizHarmonicPair_pderiv_two (m : ℕ) :
    MvPolynomial.pderiv 2 (horizHarmonicPair m).1 = 0 ∧
      MvPolynomial.pderiv 2 (horizHarmonicPair m).2 = 0 := by
  induction m with
  | zero => simp [horizHarmonicPair]
  | succ m ih => simp [horizHarmonicPair, ih.1, ih.2]

private lemma horizHarmonicPair_cauchyRiemann (m : ℕ) :
    MvPolynomial.pderiv 0 (horizHarmonicPair m).1 =
        MvPolynomial.pderiv 1 (horizHarmonicPair m).2 ∧
      MvPolynomial.pderiv 1 (horizHarmonicPair m).1 =
        -MvPolynomial.pderiv 0 (horizHarmonicPair m).2 := by
  induction m with
  | zero => simp [horizHarmonicPair]
  | succ m ih =>
    simp only [horizHarmonicPair, map_sub, map_add, Derivation.leibniz,
      MvPolynomial.pderiv_X_self, MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
      MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0), smul_eq_mul, ih.1, ih.2]
    constructor <;> ring

private lemma horizHarmonicPair_laplacian (m : ℕ) :
    MvPolynomial.laplacian (horizHarmonicPair m).1 = 0 ∧
      MvPolynomial.laplacian (horizHarmonicPair m).2 = 0 := by
  have hcr := horizHarmonicPair_cauchyRiemann m
  have hz := horizHarmonicPair_pderiv_two m
  constructor
  · rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three, hz.1, map_zero, add_zero, hcr.1, hcr.2,
      map_neg, MvPolynomial.pderiv_comm, add_neg_cancel]
  · rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three, hz.2, map_zero, add_zero]
    have h0 : MvPolynomial.pderiv 0 (horizHarmonicPair m).2 =
        -MvPolynomial.pderiv 1 (horizHarmonicPair m).1 := by rw [hcr.2, neg_neg]
    rw [h0, ← hcr.1, map_neg, MvPolynomial.pderiv_comm, neg_add_cancel]

private lemma eval_horizHarmonicPair_complex (m : ℕ) (x : Fin 3 → ℝ) :
    (⟨MvPolynomial.eval x (horizHarmonicPair m).1,
      MvPolynomial.eval x (horizHarmonicPair m).2⟩ : ℂ) =
      (⟨x 0, x 1⟩ : ℂ) ^ m := by
  induction m with
  | zero => apply Complex.ext <;> simp [horizHarmonicPair]
  | succ m ih =>
    rw [pow_succ, ← ih]
    apply Complex.ext <;> simp [horizHarmonicPair] <;> ring

private lemma eval_horizHarmonicPair_sphericalPoint3D (m : ℕ) (r ϕ θ : ℝ) :
    MvPolynomial.eval (sphericalPoint3D r ϕ θ).ofLp (horizHarmonicPair m).1 =
        (r * sin ϕ) ^ m * cos ((m : ℝ) * θ) ∧
      MvPolynomial.eval (sphericalPoint3D r ϕ θ).ofLp (horizHarmonicPair m).2 =
        (r * sin ϕ) ^ m * sin ((m : ℝ) * θ) := by
  have h := eval_horizHarmonicPair_complex m (sphericalPoint3D r ϕ θ).ofLp
  have hbase : (⟨(sphericalPoint3D r ϕ θ).ofLp 0, (sphericalPoint3D r ϕ θ).ofLp 1⟩ : ℂ) =
      ((r * sin ϕ : ℝ) : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
    apply Complex.ext <;> simp [sphericalPoint3D_def, Complex.cos_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  rw [hbase, mul_pow, Complex.cos_add_sin_mul_I_pow, ← Complex.ofReal_pow] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im,
    show ((m : ℂ) * (θ : ℂ)) = (((m : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
    at hre him
  exact ⟨hre, him⟩

private def axialLegendrePoly (ℓ m : ℕ) : MvPolynomial (Fin 3) ℝ :=
  ∑ k ∈ Finset.range ((ℓ - m) / 2 + 1),
    MvPolynomial.C
        ((Polynomial.derivative^[m] (Polynomial.legendre ℓ)).coeff (ℓ - m - 2 * k)) *
      MvPolynomial.X 2 ^ (ℓ - m - 2 * k) * (MvPolynomial.normSq (Fin 3) ℝ) ^ k

private lemma axialLegendrePoly_isHomogeneous {ℓ m : ℕ} :
    (axialLegendrePoly ℓ m).IsHomogeneous (ℓ - m) := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk ↦ ?_
  have hk_le : 2 * k ≤ ℓ - m := by rw [Finset.mem_range] at hk; omega
  have hC : (MvPolynomial.C
      ((Polynomial.derivative^[m] (Polynomial.legendre ℓ)).coeff (ℓ - m - 2 * k)) :
        MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
  have hZ : (MvPolynomial.X 2 ^ (ℓ - m - 2 * k) : MvPolynomial (Fin 3) ℝ).IsHomogeneous
      (ℓ - m - 2 * k) := by
    simpa using (MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)).pow (ℓ - m - 2 * k)
  have hR : ((MvPolynomial.normSq (Fin 3) ℝ) ^ k).IsHomogeneous (2 * k) :=
    (MvPolynomial.isHomogeneous_normSq (Fin 3) ℝ).pow k
  exact isHomogeneous_of_eq ((hC.mul hZ).mul hR) (by omega)

private lemma coeff_comp_neg_X (p : Polynomial ℝ) (j : ℕ) :
    (p.comp (-Polynomial.X)).coeff j = (-1 : ℝ) ^ j * p.coeff j := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [Polynomial.monomial_comp, neg_pow,
      show (-1 : Polynomial ℝ) ^ n = Polynomial.C ((-1 : ℝ) ^ n) by
        rw [map_pow, map_neg, map_one],
      ← mul_assoc, ← map_mul, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial,
      Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; ring
    · simp

private lemma coeff_iterate_derivative_legendre_eq_zero_of_parity {ℓ m j : ℕ}
    (hm : m ≤ ℓ) (hpar : (ℓ - m) % 2 ≠ j % 2) :
    (Polynomial.derivative^[m] (Polynomial.legendre ℓ)).coeff j = 0 := by
  set Q := Polynomial.derivative^[m] (Polynomial.legendre ℓ)
  have hcomp := congrArg (fun p : Polynomial ℝ ↦ p.coeff j)
    (Polynomial.iterate_derivative_legendre_comp_neg ℓ m)
  rw [coeff_comp_neg_X, Polynomial.coeff_C_mul] at hcomp
  have hsign : (-1 : ℝ) ^ (ℓ + m) = -((-1 : ℝ) ^ j) := by
    rcases Nat.even_or_odd j with hj_even | hj_odd
    · have hodd : Odd (ℓ + m) := by
        rw [Nat.odd_iff]
        have := Nat.even_iff.mp hj_even
        omega
      rw [hodd.neg_one_pow, hj_even.neg_one_pow]
    · have heven : Even (ℓ + m) := by
        rw [Nat.even_iff]
        have := Nat.odd_iff.mp hj_odd
        omega
      rw [heven.neg_one_pow, hj_odd.neg_one_pow]
      ring
  rw [hsign] at hcomp
  have hpow_ne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hzero : 2 * ((-1 : ℝ) ^ j * Q.coeff j) = 0 := by linarith
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left two_ne_zero)).resolve_left hpow_ne

private lemma natDegree_iterate_derivative_le (p : Polynomial ℝ) (m : ℕ) :
    (Polynomial.derivative^[m] p).natDegree ≤ p.natDegree - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (Polynomial.natDegree_derivative_le _).trans (by omega)

private lemma eval_axialLegendrePoly_sphericalPoint3D {ℓ m : ℕ} (hm : m ≤ ℓ) (r ϕ θ : ℝ) :
    MvPolynomial.eval (sphericalPoint3D r ϕ θ).ofLp (axialLegendrePoly ℓ m) =
      r ^ (ℓ - m) * (Polynomial.derivative^[m] (Polynomial.legendre ℓ)).eval (cos ϕ) := by
  set n := ℓ - m
  set Q := Polynomial.derivative^[m] (Polynomial.legendre ℓ)
  have hnsq : MvPolynomial.eval (sphericalPoint3D r ϕ θ).ofLp (MvPolynomial.normSq (Fin 3) ℝ) =
      r ^ 2 := by
    rw [MvPolynomial.eval_normSq, Fin.sum_univ_three]
    simp only [sphericalPoint3D_def, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 := sin_sq_add_cos_sq θ
    have h2 := sin_sq_add_cos_sq ϕ
    nlinarith [sq_nonneg (r * sin ϕ), sq_nonneg r]
  have hsum : MvPolynomial.eval (sphericalPoint3D r ϕ θ).ofLp (axialLegendrePoly ℓ m) =
      r ^ n * ∑ k ∈ Finset.range (n / 2 + 1), Q.coeff (n - 2 * k) * cos ϕ ^ (n - 2 * k) := by
    simp only [axialLegendrePoly, map_sum, map_mul, map_pow, MvPolynomial.eval_C,
      MvPolynomial.eval_X, hnsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
    have hz : (sphericalPoint3D r ϕ θ).ofLp 2 = r * cos ϕ := by simp [sphericalPoint3D_def]
    rw [hz, mul_pow, ← pow_mul]
    have hpow : r ^ (n - 2 * k) * r ^ (2 * k) = r ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hk_le]
    calc
      Q.coeff (n - 2 * k) * (r ^ (n - 2 * k) * cos ϕ ^ (n - 2 * k)) * r ^ (2 * k)
        = (r ^ (n - 2 * k) * r ^ (2 * k)) * (Q.coeff (n - 2 * k) * cos ϕ ^ (n - 2 * k)) := by
            ring
      _ = r ^ n * (Q.coeff (n - 2 * k) * cos ϕ ^ (n - 2 * k)) := by rw [hpow]
  rw [hsum]
  congr 1
  have hdeg : Q.natDegree ≤ n := by
    calc
      Q.natDegree ≤ (Polynomial.legendre ℓ).natDegree - m :=
        natDegree_iterate_derivative_le _ _
      _ = n := by rw [Polynomial.natDegree_legendre]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),
    ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j ↦ n % 2 = j % 2)]
  have hodd_sum : ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬n % 2 = j % 2),
      Q.coeff j * cos ϕ ^ j = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    rw [coeff_iterate_derivative_legendre_eq_zero_of_parity hm hj.2, zero_mul]
  rw [hodd_sum, add_zero]
  symm
  refine Finset.sum_nbij' (fun j ↦ (n - j) / 2) (fun k ↦ n - 2 * k) ?_ ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj; rw [Finset.mem_range]; omega
  · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_filter, Finset.mem_range]; omega
  · intro j hj; rw [Finset.mem_filter, Finset.mem_range] at hj; omega
  · intro k hk; rw [Finset.mem_range] at hk; omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    rw [show n - 2 * ((n - j) / 2) = j by omega]

private lemma laplacian_X2_pow_mul {H : MvPolynomial (Fin 3) ℝ}
    (hΔH : MvPolynomial.laplacian H = 0) (hzH : MvPolynomial.pderiv 2 H = 0) (j : ℕ) :
    MvPolynomial.laplacian (MvPolynomial.X 2 ^ j * H) =
      MvPolynomial.C (((j * (j - 1) : ℕ) : ℝ)) * MvPolynomial.X 2 ^ (j - 2) * H := by
  have hp0 : MvPolynomial.pderiv 0 (MvPolynomial.X 2 ^ j : MvPolynomial (Fin 3) ℝ) = 0 := by
    simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 0)]
  have hp1 : MvPolynomial.pderiv 1 (MvPolynomial.X 2 ^ j : MvPolynomial (Fin 3) ℝ) = 0 := by
    simp [Derivation.leibniz_pow, MvPolynomial.pderiv_X_of_ne (by decide : (2 : Fin 3) ≠ 1)]
  have hd0 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 (MvPolynomial.X 2 ^ j * H)) =
      MvPolynomial.X 2 ^ j * MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 H) := by
    simp only [Derivation.leibniz, hp0, smul_eq_mul, mul_zero, add_zero]
  have hd1 : MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 (MvPolynomial.X 2 ^ j * H)) =
      MvPolynomial.X 2 ^ j * MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 H) := by
    simp only [Derivation.leibniz, hp1, smul_eq_mul, mul_zero, add_zero]
  have hsum01 : MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 H) +
      MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 H) = 0 := by
    have h := hΔH
    rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three, hzH, map_zero, add_zero] at h
    exact h
  have hd2 : MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 (MvPolynomial.X 2 ^ j * H)) =
      MvPolynomial.C (((j * (j - 1) : ℕ) : ℝ)) * MvPolynomial.X 2 ^ (j - 2) * H := by
    match j with
    | 0 => simp [hzH]
    | 1 => simp [hzH]
    | j' + 2 =>
      have h1 : MvPolynomial.pderiv 2 (MvPolynomial.X 2 ^ (j' + 2) * H) =
          MvPolynomial.C (((j' + 2 : ℕ) : ℝ)) * MvPolynomial.X 2 ^ (j' + 1) * H := by
        simp only [Derivation.leibniz, hzH, Derivation.leibniz_pow, MvPolynomial.pderiv_X_self,
          smul_eq_mul, mul_zero, zero_add, mul_one, nsmul_eq_mul, map_natCast]
        push_cast; ring
      rw [h1, Derivation.leibniz, hzH, smul_eq_mul, smul_eq_mul, mul_zero, zero_add,
        Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero]
      simp only [Derivation.leibniz_pow, MvPolynomial.pderiv_X_self, smul_eq_mul, mul_one,
        nsmul_eq_mul, Nat.add_sub_cancel, Nat.cast_mul, map_mul, map_natCast]
      push_cast; ring
  rw [MvPolynomial.laplacian_apply, Fin.sum_univ_three, hd0, hd1, hd2, ← mul_add, hsum01,
    mul_zero, zero_add]

private lemma laplacian_normSq_pow_mul_general {q : MvPolynomial (Fin 3) ℝ} {e : ℕ}
    (hq : q.IsHomogeneous e) (k : ℕ) :
    MvPolynomial.laplacian (MvPolynomial.normSq (Fin 3) ℝ ^ k * q) =
      MvPolynomial.normSq (Fin 3) ℝ ^ k * MvPolynomial.laplacian q +
        MvPolynomial.C (((2 * k * (2 * e + 2 * k + 1) : ℕ) : ℝ)) *
          MvPolynomial.normSq (Fin 3) ℝ ^ (k - 1) * q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hhom : (MvPolynomial.normSq (Fin 3) ℝ ^ k * q).IsHomogeneous (2 * k + e) :=
      ((MvPolynomial.isHomogeneous_normSq (Fin 3) ℝ).pow k).mul hq
    rw [pow_succ', mul_assoc, MvPolynomial.laplacian_normSq_mul hhom, ih, Fintype.card_fin]
    match k with
    | 0 =>
      simp only [pow_zero, one_mul, Nat.zero_sub, Nat.mul_zero, Nat.cast_zero, map_zero, zero_mul,
        add_zero, Nat.sub_self, mul_one, nsmul_eq_mul, map_natCast]
      push_cast; ring
    | k' + 1 =>
      simp only [Nat.add_sub_cancel, nsmul_eq_mul]
      have hpow : MvPolynomial.normSq (Fin 3) ℝ * MvPolynomial.normSq (Fin 3) ℝ ^ k' =
          MvPolynomial.normSq (Fin 3) ℝ ^ (k' + 1) := by rw [pow_succ']
      rw [mul_add, ← mul_assoc, ← pow_succ']
      have hmid : MvPolynomial.normSq (Fin 3) ℝ *
          (MvPolynomial.C (((2 * (k' + 1) * (2 * e + 2 * (k' + 1) + 1) : ℕ) : ℝ)) *
            MvPolynomial.normSq (Fin 3) ℝ ^ k' * q) =
          MvPolynomial.C (((2 * (k' + 1) * (2 * e + 2 * (k' + 1) + 1) : ℕ) : ℝ)) *
            MvPolynomial.normSq (Fin 3) ℝ ^ (k' + 1) * q := by
        rw [← hpow]; ring
      rw [hmid, add_assoc]
      congr 1
      have hnat : ((2 * 3 + 4 * (2 * (k' + 1) + e) : ℕ) : MvPolynomial (Fin 3) ℝ) =
          MvPolynomial.C (((2 * 3 + 4 * (2 * (k' + 1) + e) : ℕ) : ℝ)) := by
        rw [map_natCast]
      rw [hnat, ← mul_assoc, ← add_mul, ← add_mul, ← map_add]
      congr 3
      push_cast; ring

private lemma coeff_iterate_derivative_legendre_recurrence {ℓ m k : ℕ} (hm : m ≤ ℓ)
    (hk : 2 * k + 2 ≤ ℓ - m) :
    (((ℓ - m - 2 * k) * (ℓ - m - 2 * k - 1) : ℕ) : ℝ) *
        (Polynomial.derivative^[m] (Polynomial.legendre ℓ)).coeff (ℓ - m - 2 * k) +
      (((2 * (k + 1) * (2 * ℓ - 2 * (k + 1) + 1) : ℕ) : ℝ)) *
        (Polynomial.derivative^[m] (Polynomial.legendre ℓ)).coeff (ℓ - m - 2 * (k + 1)) = 0 := by
  set Q := Polynomial.derivative^[m] (Polynomial.legendre ℓ)
  set j := ℓ - m - 2 * (k + 1)
  have hj2 : ℓ - m - 2 * k = j + 2 := by omega
  have hode := congrArg (fun p : Polynomial ℝ ↦ p.coeff j)
    (Polynomial.iterate_derivative_legendre_ode ℓ m)
  have hd1 : Polynomial.derivative^[m + 1] (Polynomial.legendre ℓ) = Polynomial.derivative Q :=
    Function.iterate_succ_apply' Polynomial.derivative m (Polynomial.legendre ℓ)
  have hd2 : Polynomial.derivative^[m + 2] (Polynomial.legendre ℓ) =
      Polynomial.derivative (Polynomial.derivative Q) := by
    rw [Function.iterate_succ_apply', hd1]
  rw [hd1, hd2, Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_sub, sub_mul,
    one_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, mul_assoc,
    Polynomial.coeff_C_mul] at hode
  have hQ2 : (Polynomial.derivative (Polynomial.derivative Q)).coeff j =
      ((j : ℝ) + 1) * ((j : ℝ) + 2) * Q.coeff (j + 2) := by
    rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]; push_cast; ring
  have hXQ1 : (Polynomial.X * Polynomial.derivative Q).coeff j = (j : ℝ) * Q.coeff j := by
    match j with
    | 0 => simp
    | j' + 1 => rw [Polynomial.coeff_X_mul, Polynomial.coeff_derivative]; push_cast; ring
  have hX2Q2 : (Polynomial.X ^ 2 * Polynomial.derivative (Polynomial.derivative Q)).coeff j =
      (j : ℝ) * ((j : ℝ) - 1) * Q.coeff j := by
    match j with
    | 0 => simp
    | 1 => simp [Polynomial.coeff_X_pow_mul']
    | j' + 2 =>
      rw [Polynomial.coeff_X_pow_mul']
      simp only [show 2 ≤ j' + 2 by omega, ↓reduceIte, Nat.add_sub_cancel,
        Polynomial.coeff_derivative]
      push_cast; ring
  rw [hQ2, hXQ1, hX2Q2] at hode
  have hcast1 : (((ℓ - m - 2 * k) * (ℓ - m - 2 * k - 1) : ℕ) : ℝ) =
      ((j : ℝ) + 2) * ((j : ℝ) + 1) := by rw [hj2]; push_cast; ring
  have hcast2 : (((2 * (k + 1) * (2 * ℓ - 2 * (k + 1) + 1) : ℕ) : ℝ)) =
      (((ℓ : ℝ) - (m : ℝ)) * ((ℓ : ℝ) + (m : ℝ) + 1) -
        (j : ℝ) * ((j : ℝ) - 1) - 2 * ((m : ℝ) + 1) * (j : ℝ)) := by
    have hj_real : (j : ℝ) = (ℓ : ℝ) - (m : ℝ) - 2 * ((k : ℝ) + 1) := by
      have : j + m + 2 * (k + 1) = ℓ := by omega
      have hcast : (j : ℝ) + (m : ℝ) + 2 * ((k : ℝ) + 1) = (ℓ : ℝ) := by exact_mod_cast this
      linarith
    have h2l : 2 * (k + 1) ≤ 2 * ℓ := by omega
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub h2l]
    push_cast; rw [hj_real]; ring
  rw [hcast1, hcast2, hj2]
  linear_combination hode

private lemma laplacian_axialLegendrePoly_mul {ℓ m : ℕ} (hm : m ≤ ℓ)
    {H : MvPolynomial (Fin 3) ℝ} (hHom : H.IsHomogeneous m)
    (hΔH : MvPolynomial.laplacian H = 0) (hzH : MvPolynomial.pderiv 2 H = 0) :
    MvPolynomial.laplacian (axialLegendrePoly ℓ m * H) = 0 := by
  set n := ℓ - m
  set M := n / 2
  set Q := Polynomial.derivative^[m] (Polynomial.legendre ℓ)
  rw [axialLegendrePoly, Finset.sum_mul, map_sum]
  have hterm : ∀ k ∈ Finset.range (M + 1),
      MvPolynomial.laplacian (MvPolynomial.C (Q.coeff (n - 2 * k)) *
        MvPolynomial.X 2 ^ (n - 2 * k) * MvPolynomial.normSq (Fin 3) ℝ ^ k * H) =
      MvPolynomial.C (Q.coeff (n - 2 * k) * (((n - 2 * k) * (n - 2 * k - 1) : ℕ) : ℝ)) *
          MvPolynomial.normSq (Fin 3) ℝ ^ k * MvPolynomial.X 2 ^ (n - 2 * k - 2) * H +
        MvPolynomial.C (Q.coeff (n - 2 * k) * (((2 * k * (2 * ℓ - 2 * k + 1) : ℕ) : ℝ))) *
          MvPolynomial.normSq (Fin 3) ℝ ^ (k - 1) * MvPolynomial.X 2 ^ (n - 2 * k) * H := by
    intro k hk
    have hk_le : 2 * k ≤ n := by rw [Finset.mem_range] at hk; omega
    have hrearr : MvPolynomial.C (Q.coeff (n - 2 * k)) *
        MvPolynomial.X 2 ^ (n - 2 * k) * MvPolynomial.normSq (Fin 3) ℝ ^ k * H =
        Q.coeff (n - 2 * k) • (MvPolynomial.normSq (Fin 3) ℝ ^ k *
          (MvPolynomial.X 2 ^ (n - 2 * k) * H)) := by
      rw [MvPolynomial.smul_eq_C_mul]; ring
    have hq_hom : (MvPolynomial.X 2 ^ (n - 2 * k) * H).IsHomogeneous (n - 2 * k + m) := by
      have hX := (MvPolynomial.isHomogeneous_X ℝ (2 : Fin 3)).pow (n - 2 * k)
      rw [one_mul] at hX
      exact hX.mul hHom
    rw [hrearr, map_smul, laplacian_normSq_pow_mul_general hq_hom k,
      laplacian_X2_pow_mul hΔH hzH (n - 2 * k), MvPolynomial.smul_eq_C_mul]
    rw [show 2 * (n - 2 * k + m) + 2 * k + 1 = 2 * ℓ - 2 * k + 1 by omega]
    simp only [map_mul]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
  have hA : ∑ k ∈ Finset.range (M + 1),
      MvPolynomial.C (Q.coeff (n - 2 * k) * (((n - 2 * k) * (n - 2 * k - 1) : ℕ) : ℝ)) *
        MvPolynomial.normSq (Fin 3) ℝ ^ k * MvPolynomial.X 2 ^ (n - 2 * k - 2) * H =
      ∑ k ∈ Finset.range M,
        MvPolynomial.C (Q.coeff (n - 2 * k) * (((n - 2 * k) * (n - 2 * k - 1) : ℕ) : ℝ)) *
          MvPolynomial.normSq (Fin 3) ℝ ^ k * MvPolynomial.X 2 ^ (n - 2 * k - 2) * H := by
    rw [Finset.sum_range_succ]
    have hlast : (n - 2 * M) * (n - 2 * M - 1) = 0 := by
      have : n - 2 * M ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp this with h0 | h1
      · rw [h0]
      · rw [h1]
    simp [hlast]
  have hB : ∑ k ∈ Finset.range (M + 1),
      MvPolynomial.C (Q.coeff (n - 2 * k) * (((2 * k * (2 * ℓ - 2 * k + 1) : ℕ) : ℝ))) *
        MvPolynomial.normSq (Fin 3) ℝ ^ (k - 1) * MvPolynomial.X 2 ^ (n - 2 * k) * H =
      ∑ k ∈ Finset.range M,
        MvPolynomial.C (Q.coeff (n - 2 * (k + 1)) *
            (((2 * (k + 1) * (2 * ℓ - 2 * (k + 1) + 1) : ℕ) : ℝ))) *
          MvPolynomial.normSq (Fin 3) ℝ ^ k * MvPolynomial.X 2 ^ (n - 2 * k - 2) * H := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show n - 2 * (k + 1) = n - 2 * k - 2 by omega]
  rw [hA, hB, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hk2 : 2 * k + 2 ≤ ℓ - m := by rw [Finset.mem_range] at hk; omega
  have hrec := coeff_iterate_derivative_legendre_recurrence hm hk2
  have hfac : MvPolynomial.C (Q.coeff (n - 2 * k) * (((n - 2 * k) * (n - 2 * k - 1) : ℕ) : ℝ)) *
        MvPolynomial.normSq (Fin 3) ℝ ^ k * MvPolynomial.X 2 ^ (n - 2 * k - 2) * H +
      MvPolynomial.C (Q.coeff (n - 2 * (k + 1)) *
          (((2 * (k + 1) * (2 * ℓ - 2 * (k + 1) + 1) : ℕ) : ℝ))) *
        MvPolynomial.normSq (Fin 3) ℝ ^ k * MvPolynomial.X 2 ^ (n - 2 * k - 2) * H =
      MvPolynomial.C ((((n - 2 * k) * (n - 2 * k - 1) : ℕ) : ℝ) * Q.coeff (n - 2 * k) +
          (((2 * (k + 1) * (2 * ℓ - 2 * (k + 1) + 1) : ℕ) : ℝ)) * Q.coeff (n - 2 * (k + 1))) *
        MvPolynomial.normSq (Fin 3) ℝ ^ k * MvPolynomial.X 2 ^ (n - 2 * k - 2) * H := by
    simp only [map_add, map_mul]; ring
  rw [hfac, hrec, map_zero, zero_mul, zero_mul, zero_mul]

/-- Explicit real cosine solid harmonic polynomial of degree `ℓ` and azimuthal order `m` in `ℝ³`,
normalized with the Condon--Shortley phase `(-1)^m` to match `Real.assocLegendre ℓ m`. -/
def solidHarmonicCos (ℓ m : ℕ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C ((-1 : ℝ) ^ m) * axialLegendrePoly ℓ m * (horizHarmonicPair m).1

/-- Explicit real sine solid harmonic polynomial of degree `ℓ` and azimuthal order `m` in `ℝ³`,
normalized with the Condon--Shortley phase `(-1)^m` to match `Real.assocLegendre ℓ m`. -/
def solidHarmonicSin (ℓ m : ℕ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.C ((-1 : ℝ) ^ m) * axialLegendrePoly ℓ m * (horizHarmonicPair m).2

/-- Every cosine solid harmonic `Real.solidHarmonicCos ℓ m` (`m ≤ ℓ`) is a homogeneous harmonic
polynomial of degree `ℓ` in `ℝ³`. -/
theorem solidHarmonicCos_mem_harmonicSubmodule {ℓ m : ℕ} (hm : m ≤ ℓ) :
    solidHarmonicCos ℓ m ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff, solidHarmonicCos]
  constructor
  · have hC : (MvPolynomial.C ((-1 : ℝ) ^ m) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    exact isHomogeneous_of_eq
      ((hC.mul axialLegendrePoly_isHomogeneous).mul (horizHarmonicPair_isHomogeneous m).1)
      (by omega)
  · rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul,
      laplacian_axialLegendrePoly_mul hm (horizHarmonicPair_isHomogeneous m).1
        (horizHarmonicPair_laplacian m).1 (horizHarmonicPair_pderiv_two m).1,
      smul_zero]

/-- Every sine solid harmonic `Real.solidHarmonicSin ℓ m` (`m ≤ ℓ`) is a homogeneous harmonic
polynomial of degree `ℓ` in `ℝ³`. -/
theorem solidHarmonicSin_mem_harmonicSubmodule {ℓ m : ℕ} (hm : m ≤ ℓ) :
    solidHarmonicSin ℓ m ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ ℓ := by
  rw [MvPolynomial.mem_harmonicSubmodule_iff, solidHarmonicSin]
  constructor
  · have hC : (MvPolynomial.C ((-1 : ℝ) ^ m) : MvPolynomial (Fin 3) ℝ).IsHomogeneous 0 :=
      MvPolynomial.isHomogeneous_C _ _
    exact isHomogeneous_of_eq
      ((hC.mul axialLegendrePoly_isHomogeneous).mul (horizHarmonicPair_isHomogeneous m).2)
      (by omega)
  · rw [mul_assoc, ← MvPolynomial.smul_eq_C_mul, map_smul,
      laplacian_axialLegendrePoly_mul hm (horizHarmonicPair_isHomogeneous m).2
        (horizHarmonicPair_laplacian m).2 (horizHarmonicPair_pderiv_two m).2,
      smul_zero]

/-- Spherical-coordinate evaluation of `Real.solidHarmonicCos ℓ m` (`m ≤ ℓ`, `ϕ ∈ [0, π]`):
`r^ℓ P_ℓ^m(cos ϕ) cos(m θ)`. -/
theorem eval_solidHarmonicCos_sphericalPoint3D {ℓ m : ℕ} (hm : m ≤ ℓ)
    (r : ℝ) {ϕ : ℝ} (hϕ : ϕ ∈ Set.Icc 0 Real.pi) (θ : ℝ) :
    MvPolynomial.eval (sphericalPoint3D r ϕ θ).ofLp (solidHarmonicCos ℓ m) =
      r ^ ℓ * assocLegendre ℓ (m : ℤ) (cos ϕ) * cos ((m : ℝ) * θ) := by
  rw [solidHarmonicCos, map_mul, map_mul, MvPolynomial.eval_C,
    eval_axialLegendrePoly_sphericalPoint3D hm r ϕ θ,
    (eval_horizHarmonicPair_sphericalPoint3D m r ϕ θ).1,
    assocLegendre_cos ℓ (m : ℤ) hϕ]
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast, mul_pow]
  have hpow : r ^ (ℓ - m) * r ^ m = r ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hm]
  calc
    (-1 : ℝ) ^ m *
        (r ^ (ℓ - m) * (Polynomial.derivative^[m] (Polynomial.legendre ℓ)).eval (cos ϕ)) *
        (r ^ m * sin ϕ ^ m * cos ((m : ℝ) * θ))
      = (r ^ (ℓ - m) * r ^ m) *
          ((-1 : ℝ) ^ m * sin ϕ ^ m *
            (Polynomial.derivative^[m] (Polynomial.legendre ℓ)).eval (cos ϕ)) *
          cos ((m : ℝ) * θ) := by ring
    _ = r ^ ℓ * ((-1 : ℝ) ^ m * sin ϕ ^ m *
          (Polynomial.derivative^[m] (Polynomial.legendre ℓ)).eval (cos ϕ)) *
        cos ((m : ℝ) * θ) := by rw [hpow]

/-- Spherical-coordinate evaluation of `Real.solidHarmonicSin ℓ m` (`m ≤ ℓ`, `ϕ ∈ [0, π]`):
`r^ℓ P_ℓ^m(cos ϕ) sin(m θ)`. -/
theorem eval_solidHarmonicSin_sphericalPoint3D {ℓ m : ℕ} (hm : m ≤ ℓ)
    (r : ℝ) {ϕ : ℝ} (hϕ : ϕ ∈ Set.Icc 0 Real.pi) (θ : ℝ) :
    MvPolynomial.eval (sphericalPoint3D r ϕ θ).ofLp (solidHarmonicSin ℓ m) =
      r ^ ℓ * assocLegendre ℓ (m : ℤ) (cos ϕ) * sin ((m : ℝ) * θ) := by
  rw [solidHarmonicSin, map_mul, map_mul, MvPolynomial.eval_C,
    eval_axialLegendrePoly_sphericalPoint3D hm r ϕ θ,
    (eval_horizHarmonicPair_sphericalPoint3D m r ϕ θ).2,
    assocLegendre_cos ℓ (m : ℤ) hϕ]
  simp only [Int.natCast_nonneg, ↓reduceIte, Int.natAbs_natCast, mul_pow]
  have hpow : r ^ (ℓ - m) * r ^ m = r ^ ℓ := by rw [← pow_add, Nat.sub_add_cancel hm]
  calc
    (-1 : ℝ) ^ m *
        (r ^ (ℓ - m) * (Polynomial.derivative^[m] (Polynomial.legendre ℓ)).eval (cos ϕ)) *
        (r ^ m * sin ϕ ^ m * sin ((m : ℝ) * θ))
      = (r ^ (ℓ - m) * r ^ m) *
          ((-1 : ℝ) ^ m * sin ϕ ^ m *
            (Polynomial.derivative^[m] (Polynomial.legendre ℓ)).eval (cos ϕ)) *
          sin ((m : ℝ) * θ) := by ring
    _ = r ^ ℓ * ((-1 : ℝ) ^ m * sin ϕ ^ m *
          (Polynomial.derivative^[m] (Polynomial.legendre ℓ)).eval (cos ϕ)) *
        sin ((m : ℝ) * θ) := by rw [hpow]

private lemma sphericalPoint3D_unit_scale {r : ℝ} (hr : 0 < r) (ϕ θ : ℝ) :
    ‖sphericalPoint3D r ϕ θ‖⁻¹ • sphericalPoint3D r ϕ θ = sphericalPoint3D 1 ϕ θ := by
  rw [norm_sphericalPoint3D, abs_of_pos hr]
  ext i
  fin_cases i <;>
    simp [sphericalPoint3D_def, PiLp.smul_apply, smul_eq_mul, mul_assoc,
      inv_mul_cancel_left₀ hr.ne']

/-- Explicit spherical-coordinate formula for the cosine 3D ball harmonic-Bessel eigenmode
(`0 < s`, `0 < r`, `ϕ ∈ [0, π]`):
`(s / 2)^{-(ℓ + 1/2)} r^{-1/2} J_{ℓ + 1/2}(s r) P_ℓ^m(cos ϕ) cos(m θ)`. -/
theorem ballHarmonicMode_solidHarmonicCos_sphericalPoint3D {ℓ m : ℕ} (hm : m ≤ ℓ)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {ϕ : ℝ} (hϕ : ϕ ∈ Set.Icc 0 Real.pi) (θ : ℝ) :
    ballHarmonicMode ℓ s (solidHarmonicCos ℓ m) (sphericalPoint3D r ϕ θ) =
      (s / 2) ^ (-((ℓ : ℝ) + 1 / 2)) * r ^ (-(1 / 2 : ℝ)) *
        besselJ ((ℓ : ℝ) + 1 / 2) (s * r) *
        assocLegendre ℓ (m : ℤ) (cos ϕ) * cos ((m : ℝ) * θ) := by
  have hx_ne : sphericalPoint3D r ϕ θ ≠ 0 := by
    intro h0
    have hnorm := norm_sphericalPoint3D r ϕ θ
    rw [h0, norm_zero, abs_of_pos hr] at hnorm
    exact hr.ne hnorm
  rw [ballHarmonicMode_fin_three_spherical hs (solidHarmonicCos_mem_harmonicSubmodule hm) hx_ne,
    sphericalPoint3D_unit_scale hr ϕ θ, norm_sphericalPoint3D, abs_of_pos hr,
    eval_solidHarmonicCos_sphericalPoint3D hm 1 hϕ θ, one_pow, one_mul]
  ring

/-- Explicit spherical-coordinate formula for the sine 3D ball harmonic-Bessel eigenmode
(`0 < s`, `0 < r`, `ϕ ∈ [0, π]`):
`(s / 2)^{-(ℓ + 1/2)} r^{-1/2} J_{ℓ + 1/2}(s r) P_ℓ^m(cos ϕ) sin(m θ)`. -/
theorem ballHarmonicMode_solidHarmonicSin_sphericalPoint3D {ℓ m : ℕ} (hm : m ≤ ℓ)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {ϕ : ℝ} (hϕ : ϕ ∈ Set.Icc 0 Real.pi) (θ : ℝ) :
    ballHarmonicMode ℓ s (solidHarmonicSin ℓ m) (sphericalPoint3D r ϕ θ) =
      (s / 2) ^ (-((ℓ : ℝ) + 1 / 2)) * r ^ (-(1 / 2 : ℝ)) *
        besselJ ((ℓ : ℝ) + 1 / 2) (s * r) *
        assocLegendre ℓ (m : ℤ) (cos ϕ) * sin ((m : ℝ) * θ) := by
  have hx_ne : sphericalPoint3D r ϕ θ ≠ 0 := by
    intro h0
    have hnorm := norm_sphericalPoint3D r ϕ θ
    rw [h0, norm_zero, abs_of_pos hr] at hnorm
    exact hr.ne hnorm
  rw [ballHarmonicMode_fin_three_spherical hs (solidHarmonicSin_mem_harmonicSubmodule hm) hx_ne,
    sphericalPoint3D_unit_scale hr ϕ θ, norm_sphericalPoint3D, abs_of_pos hr,
    eval_solidHarmonicSin_sphericalPoint3D hm 1 hϕ θ, one_pow, one_mul]
  ring

/-! ### Concrete three-dimensional non-vacuity witnesses -/

/-- Closed-form radial ground mode on the unit 3-ball: away from the origin,
`ballHarmonicMode 0 π 1 x = (2 / (π * √π)) * (sin (π * ‖x‖) / ‖x‖)`. -/
theorem ballHarmonicMode_fin_three_zero_pi {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ballHarmonicMode 0 Real.pi (1 : MvPolynomial (Fin 3) ℝ) x =
      2 / (Real.pi * √Real.pi) * (sin (Real.pi * ‖x‖) / ‖x‖) := by
  have h1 : (1 : MvPolynomial (Fin 3) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0 := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    exact ⟨MvPolynomial.isHomogeneous_one _ _, by simp [MvPolynomial.laplacian_apply]⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hsph := ballHarmonicMode_fin_three_spherical pi_pos h1 hx
  rw [Nat.cast_zero, zero_add, map_one, mul_one,
    besselJ_one_half (mul_pos pi_pos hnx)] at hsph
  rw [hsph, rpow_neg (half_pos pi_pos).le, rpow_neg hnx.le, ← sqrt_eq_rpow, ← sqrt_eq_rpow]
  have hsq : (√(Real.pi / 2))⁻¹ * (√‖x‖)⁻¹ * √(2 / (Real.pi * (Real.pi * ‖x‖))) =
      2 / (Real.pi * √Real.pi * ‖x‖) := by
    have hpi : 0 < Real.pi := pi_pos
    have hlhs_nonneg :
        0 ≤ (√(Real.pi / 2))⁻¹ * (√‖x‖)⁻¹ * √(2 / (Real.pi * (Real.pi * ‖x‖))) := by positivity
    have hrhs_nonneg : 0 ≤ 2 / (Real.pi * √Real.pi * ‖x‖) := by positivity
    rw [← sq_eq_sq₀ hlhs_nonneg hrhs_nonneg]
    rw [mul_pow, mul_pow, inv_pow, inv_pow, div_pow, mul_pow, mul_pow,
      sq_sqrt (half_pos hpi).le, sq_sqrt hnx.le, sq_sqrt (by positivity), sq_sqrt hpi.le]
    field_simp [hpi.ne', hnx.ne']
  calc
    (√(Real.pi / 2))⁻¹ * (√‖x‖)⁻¹ * (√(2 / (Real.pi * (Real.pi * ‖x‖))) * sin (Real.pi * ‖x‖))
      = ((√(Real.pi / 2))⁻¹ * (√‖x‖)⁻¹ * √(2 / (Real.pi * (Real.pi * ‖x‖)))) *
          sin (Real.pi * ‖x‖) := by ring
    _ = 2 / (Real.pi * √Real.pi * ‖x‖) * sin (Real.pi * ‖x‖) := by rw [hsq]
    _ = 2 / (Real.pi * √Real.pi) * (sin (Real.pi * ‖x‖) / ‖x‖) := by ring

/-- Concrete non-vacuity witness: `π ^ 2` is a Dirichlet Laplacian eigenvalue on the unit 3-ball
`B_1(0) ⊂ ℝ³`, realized by the smooth radial mode `ballHarmonicMode 0 π 1`. -/
theorem isDirichletEigenvalue_laplacian_openBall_three_pi_sq :
    TauCeti.PDE.IsDirichletEigenvalue volume (openBallOpens 3 1) (fun _ ↦ 1) 0 0
      (Real.pi ^ 2) := by
  have hz : besselJ ((0 : ℕ) + ((3 : ℕ) - 2 : ℝ) / 2) (Real.pi * 1) = 0 := by
    have h12 : ((0 : ℕ) : ℝ) + (((3 : ℕ) : ℝ) - 2) / 2 = 1 / 2 := by norm_num
    rw [h12, mul_one, besselJ_one_half pi_pos, sin_pi, mul_zero]
  have h1 : (1 : MvPolynomial (Fin 3) ℝ) ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0 := by
    rw [MvPolynomial.mem_harmonicSubmodule_iff]
    exact ⟨MvPolynomial.isHomogeneous_one _ _, by simp [MvPolynomial.laplacian_apply]⟩
  let P : MvPolynomial.harmonicSubmodule (Fin 3) ℝ 0 := ⟨1, h1⟩
  let L := ballHarmonicModeW1p0LinearMap (d := 3) 0 zero_lt_one pi_pos hz
  have hu_ne : L P ≠ 0 := fun h0 ↦ one_ne_zero (congrArg Subtype.val
    (ballHarmonicModeW1p0LinearMap_injective (by omega) 0 zero_lt_one pi_pos hz
      (h0.trans (map_zero L).symm)))
  exact (TauCeti.PDE.isDirichletEigenvalue_iff _).2
    ⟨L P, hu_ne, fun v ↦ energyFormH1_ballHarmonicModeW1p0LinearMap 0 zero_lt_one pi_pos hz P v⟩

/-- Concrete multiplicity-3 witness on the unit 3-ball `B_1(0) ⊂ ℝ³`: the three coordinate
polynomials `X 0, X 1, X 2 ∈ harmonicSubmodule (Fin 3) ℝ 1` produce three linearly independent
weak Dirichlet eigenfunctions in `H¹₀(B_1(0))` for every eigenvalue `j_{3/2, m}^2` (`m ≥ 1`). -/
theorem linearIndependent_ballHarmonicModeW1p0_coord_three {m : ℕ} (hm : 1 ≤ m) :
    let hz : besselJ (((1 : ℕ) : ℝ) + (((3 : ℕ) : ℝ) - 2) / 2)
        (besselJOrderZero (3 / 2) m * 1) = 0 := by
      have h32 : ((1 : ℕ) : ℝ) + (((3 : ℕ) : ℝ) - 2) / 2 = 3 / 2 := by norm_num
      rw [h32, mul_one]
      exact besselJ_besselJOrderZero (by norm_num) hm
    let hs : 0 < besselJOrderZero (3 / 2) m := besselJOrderZero_pos (by norm_num) hm
    LinearIndependent ℝ fun i : Fin 3 ↦
      ballHarmonicModeW1p0LinearMap (d := 3) 1 zero_lt_one hs hz
        ⟨MvPolynomial.X i, by
          rw [MvPolynomial.mem_harmonicSubmodule_iff]
          exact ⟨MvPolynomial.isHomogeneous_X _ _, MvPolynomial.laplacian_X i⟩⟩ := by
  intro hz hs
  let f : Fin 3 → MvPolynomial.harmonicSubmodule (Fin 3) ℝ 1 := fun i ↦
    ⟨MvPolynomial.X i, by
      rw [MvPolynomial.mem_harmonicSubmodule_iff]
      exact ⟨MvPolynomial.isHomogeneous_X _ _, MvPolynomial.laplacian_X i⟩⟩
  have hf : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsub : (∑ j : Fin 3, c j • (f j : MvPolynomial (Fin 3) ℝ)) = 0 := by
      simpa using congrArg Subtype.val hc
    have hval := congrArg (MvPolynomial.eval (Pi.single i (1 : ℝ))) hsub
    simp only [f, map_sum, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X, map_zero, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hval
    exact hval
  exact hf.map' (ballHarmonicModeW1p0LinearMap (d := 3) 1 zero_lt_one hs hz)
    (LinearMap.ker_eq_bot.2
      (ballHarmonicModeW1p0LinearMap_injective (by omega) 1 zero_lt_one hs hz))

end Real

end
