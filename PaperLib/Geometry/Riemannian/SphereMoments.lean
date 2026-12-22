/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import PaperLib.Geometry.Riemannian.IsometryLaplacian
public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Basic
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Boundary.Chart
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem.Weak
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.Topology.Instances.Matrix

/-!
# Sphere Coordinate Operators, Volume Proportionality, Even Moments, and Spectral Energy Bounds

Extends `PaperLib.Geometry.Riemannian.SphereLaplacian` under standard Lean axioms with coordinate
gradient and Laplacian identities, proportionality between `TauCeti.Manifold.riemannianVolume` and
`TauCeti.Probability.uniformSphereMeasure`, coordinate reflection isometries, exact Gamma formulas
for all even monomial moments on `S^d`, and spectral lower bounds on `∫ ‖∇ u‖²` under spherical
harmonic orthogonality.

## Main definitions

* `PaperLib.Geometry.Riemannian.coordReflectionLinearIsometryEquiv`: coordinate reflection
  `x ↦ update x i (-x i)` as a linear isometry equivalence on `ℝ^{d+1}`.
* `PaperLib.Geometry.Riemannian.coordReflectionSphereIsometry`: restriction of coordinate reflection
  to a Riemannian isometry of the round unit sphere `S^d`.

## Main results

* Height, coordinate, and polynomial gradient/Laplacian operators:
  `PaperLib.Geometry.Riemannian.inner_mgradient_inner_coe_sphere`,
  `PaperLib.Geometry.Riemannian.hessian_inner_coe_sphere`,
  `PaperLib.Geometry.Riemannian.laplaceBeltrami_inner_coe_sphere`,
  `PaperLib.Geometry.Riemannian.inner_mgradient_coord_sphere`,
  `PaperLib.Geometry.Riemannian.laplaceBeltrami_coord_sphere`,
  `PaperLib.Geometry.Riemannian.mgradient_sphereEval`,
  `PaperLib.Geometry.Riemannian.inner_mgradient_sphereEval`,
  `PaperLib.Geometry.Riemannian.laplaceBeltrami_sphereEval` (reusing
  `MvPolynomial.contMDiff_sphereEval` and
  `MvPolynomial.laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule` from
  `PaperLib.Geometry.Riemannian.SphereLaplacian`).
* Volume proportionality and coordinate reflections:
  `PaperLib.Geometry.Riemannian.riemannianTotalVolume_sphere_pos`,
  `PaperLib.Geometry.Riemannian.measure_eq_smul_uniformSphereMeasure_of_isInvariant`,
  `PaperLib.Geometry.Riemannian.riemannianVolume_sphere_eq_smul_uniformSphereMeasure`,
  `PaperLib.Geometry.Riemannian.integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure`,
  `PaperLib.Geometry.Riemannian.average_riemannianVolume_sphere_eq_uniformSphereMeasure`,
  `PaperLib.Geometry.Riemannian.coordReflectionSphereIsometry_def`,
  `PaperLib.Geometry.Riemannian.isometry_reflection_coord_sphere`.
* Even monomial moments and spectral Dirichlet energy bound:
  `PaperLib.Geometry.Riemannian.integral_prod_pow_two_mul_uniformSphereMeasure`,
  `PaperLib.Geometry.Riemannian.integral_coord_sq_uniformSphereMeasure`,
  `PaperLib.Geometry.Riemannian.integral_coord_pow_four_uniformSphereMeasure`,
  `PaperLib.Geometry.Riemannian.integral_coord_sq_mul_coord_sq_uniformSphereMeasure`,
  `PaperLib.Geometry.Riemannian.integral_coord_pow_four_mul_coord_sq_uniformSphereMeasure`,
  `PaperLib.Geometry.Riemannian.le_integral_norm_sq_mgradient_sphere_of_ortho`.

## References

* K. E. Atkinson and W. Han, *Spherical Harmonics and Approximations on the Unit Sphere:
  An Introduction*, Lecture Notes in Mathematics **2044**, Springer, 2012.
  DOI: `10.1007/978-3-642-25983-8`.
* E. M. Stein and G. Weiss, *Introduction to Fourier Analysis on Euclidean Spaces*,
  Princeton University Press, 1972. DOI: `10.1515/9781400883899`.
* I. Chavel, *Eigenvalues in Riemannian Geometry*, Academic Press, 1984.
  DOI: `10.1016/s0079-8169(08)x6051-9`.
* Davide Buoso, Vladimir Lotoreichik, *A note on the failure of Payne's inequality on manifolds
  with boundary*, arXiv:2610.20097 (2026) (source licensed under CC BY 4.0).

## Tags

round sphere, Laplace-Beltrami operator, spherical harmonics, uniform sphere measure,
spherical moments, Dirichlet energy
-/

open Bundle CovariantDerivative Manifold MeasureTheory Metric Module MvPolynomial Set
open TauCeti TauCeti.Manifold TauCeti.Probability
open scoped ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

namespace PaperLib.Geometry.Riemannian

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Height functions, polynomial restrictions, and spherical harmonics -/

section HeightFunctions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {d : ℕ}
  [Fact (Module.finrank ℝ E = d + 1)]

private lemma contMDiff_height (a : E) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) :=
  ((innerSL ℝ a).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top

private lemma mvfderiv_coe_mgradient_height_eq (a : E) (p : sphere (0 : E) 1)
    (v : TangentSpace (𝓡 d) p) :
    mvfderiv (𝓡 d) (fun y : sphere (0 : E) 1 ↦ mvfderiv (𝓡 d) ((↑) : sphere (0 : E) 1 → E) y
        (mgradient (𝓡 d) (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) y)) p v =
      -(⟪a, mvfderiv (𝓡 d) ((↑) : sphere (0 : E) 1 → E) p v⟫_ℝ • (p : E) +
        ⟪a, (p : E)⟫_ℝ • mvfderiv (𝓡 d) ((↑) : sphere (0 : E) 1 → E) p v) := by
  have hι : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E) ((↑) : sphere (0 : E) 1 → E) p :=
    (contMDiff_coe_sphere (m := 1) p).mdifferentiableAt one_ne_zero
  have hh : MDifferentiableAt (𝓡 d) 𝓘(ℝ) (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) p :=
    (contMDiff_height a p).mdifferentiableAt (by simp)
  have hhι : MDifferentiableAt (𝓡 d) 𝓘(ℝ, E)
      (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ • (q : E)) p := hh.smul hι
  rw [show (fun y : sphere (0 : E) 1 ↦ mvfderiv (𝓡 d) ((↑) : sphere (0 : E) 1 → E) y
        (mgradient (𝓡 d) (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) y)) =
      fun y : sphere (0 : E) 1 ↦ a - ⟪a, (y : E)⟫_ℝ • (y : E) from
      funext (mvfderiv_coe_mgradient_inner_coe_sphere a),
    mvfderiv_fun_sub mdifferentiableAt_const hhι, mvfderiv_const, mvfderiv_fun_smul hh hι]
  simp only [zero_sub, neg_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    mvfderiv_inner_coe_sphere]; rw [add_comm]

/-- Inner product of the round gradients of two height functions `q ↦ ⟪a, q⟫` and `q ↦ ⟪b, q⟫`
on `S^d ⊆ E`: `⟪∇h_a, ∇h_b⟫_p = ⟪a, b⟫ - ⟪a, p⟫ ⟪b, p⟫`. -/
public theorem inner_mgradient_inner_coe_sphere (a b : E) (p : sphere (0 : E) 1) :
    inner ℝ (mgradient (𝓡 d) (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) p)
        (mgradient (𝓡 d) (fun q : sphere (0 : E) 1 ↦ ⟪b, (q : E)⟫_ℝ) p) =
      ⟪a, b⟫_ℝ - ⟪a, (p : E)⟫_ℝ * ⟪b, (p : E)⟫_ℝ := by
  have hp : ⟪(p : E), (p : E)⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere p, one_pow]
  rw [inner_tangentSpace_sphere, mvfderiv_coe_mgradient_inner_coe_sphere,
    mvfderiv_coe_mgradient_inner_coe_sphere, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
    hp, real_inner_comm (p : E) b]; ring

/-- The Riemannian Hessian of a height function `q ↦ ⟪a, q⟫` on the round unit sphere is
`-⟪a, p⟫` times the round metric. -/
public theorem hessian_inner_coe_sphere (a : E) (p : sphere (0 : E) 1)
    (u v : TangentSpace (𝓡 d) p) :
    hessian (𝓡 d) (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) p u v =
      -⟪a, (p : E)⟫_ℝ * inner ℝ u v := by
  let c : E := mvfderiv (𝓡 d) ((↑) : sphere (0 : E) 1 → E) p u
  have hXcu : mgradient (𝓡 d) (fun q : sphere (0 : E) 1 ↦ ⟪c, (q : E)⟫_ℝ) p = u := by
    apply injective_mvfderiv_subtypeVal_sphere p
    rw [mvfderiv_coe_mgradient_inner_coe_sphere, real_inner_comm,
      inner_coe_mvfderiv_subtypeVal_sphere, zero_smul, sub_zero]
  rw [ModelWithCorners.hessian_eq_inner_leviCivitaConnection_mgradient, ← hXcu,
    (isLeviCivitaConnection_leviCivitaConnection (I := 𝓡 d)).inner_apply_eq_inner_mvfderiv
      (contMDiff_coe_sphere (m := 2) p) (Filter.Eventually.of_forall inner_tangentSpace_sphere)
      ((contMDiff_mgradient (n := ∞) (contMDiff_height c) p).mdifferentiableAt (by simp))
      ((contMDiff_mgradient (n := ∞) (contMDiff_height a) p).mdifferentiableAt (by simp)),
    hXcu, mvfderiv_coe_mgradient_height_eq]
  simp only [inner_neg_left, inner_add_left, real_inner_smul_left,
    inner_coe_mvfderiv_subtypeVal_sphere, ← inner_tangentSpace_sphere]; ring

/-- **Eigenvalue equation for height functions on the round sphere:** `Δ_{S^d} h_a = -d · h_a`. -/
public theorem laplaceBeltrami_inner_coe_sphere (a : E) (p : sphere (0 : E) 1) :
    laplaceBeltrami (𝓡 d) (fun q : sphere (0 : E) 1 ↦ ⟪a, (q : E)⟫_ℝ) p =
      -(d : ℝ) * ⟪a, (p : E)⟫_ℝ := by
  rw [laplaceBeltrami_eq_finrank_mul_of_hessian_eq_mul_inner (hessian_inner_coe_sphere a p),
    finrank_euclideanSpace_fin]; ring

end HeightFunctions

section CoordinateAndPolynomials

variable {d : ℕ}

private lemma coord_eq_height (i : Fin (d + 1)) :
    (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (q : EuclideanSpace ℝ (Fin (d + 1))) i) =
      fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        ⟪EuclideanSpace.single i (1 : ℝ), (q : EuclideanSpace ℝ (Fin (d + 1)))⟫_ℝ :=
  funext fun _ ↦ by rw [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]

/-- Inner product of the round gradients of two coordinate functions on `S^d ⊆ ℝ^{d+1}`:
`⟪∇ x_i, ∇ x_j⟫_p = δ_{ij} - p_i p_j`. -/
public theorem inner_mgradient_coord_sphere (i j : Fin (d + 1))
    (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    inner ℝ
        (mgradient (𝓡 d) (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          (q : EuclideanSpace ℝ (Fin (d + 1))) i) p)
        (mgradient (𝓡 d) (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
          (q : EuclideanSpace ℝ (Fin (d + 1))) j) p) =
      (if i = j then (1 : ℝ) else 0) -
        (p : EuclideanSpace ℝ (Fin (d + 1))) i * (p : EuclideanSpace ℝ (Fin (d + 1))) j := by
  rw [coord_eq_height i, coord_eq_height j, inner_mgradient_inner_coe_sphere]
  simp only [EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]
  by_cases hij : i = j <;> simp [hij]

/-- Laplace–Beltrami operator on the `j`-th coordinate function on `S^d`: `Δ_{S^d} x_j = -d x_j`. -/
public theorem laplaceBeltrami_coord_sphere (j : Fin (d + 1))
    (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    laplaceBeltrami (𝓡 d) (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (q : EuclideanSpace ℝ (Fin (d + 1))) j) p =
      -(d : ℝ) * (p : EuclideanSpace ℝ (Fin (d + 1))) j := by
  rw [coord_eq_height j, laplaceBeltrami_inner_coe_sphere, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real, one_mul]

private lemma contMDiff_coord_sphere (j : Fin (d + 1)) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
      (q : EuclideanSpace ℝ (Fin (d + 1))) j) := by
  rw [coord_eq_height j]; exact contMDiff_height (EuclideanSpace.single j (1 : ℝ))

private lemma pderiv_X_eq_ite (i k : Fin (d + 1)) :
    MvPolynomial.pderiv i (X k : MvPolynomial (Fin (d + 1)) ℝ) =
      if k = i then (1 : MvPolynomial (Fin (d + 1)) ℝ) else 0 := by
  rw [pderiv_X]; split_ifs with hki
  · subst hki; simp
  · exact Pi.single_eq_of_ne hki _

/-- The round gradient of a polynomial restriction `sphereEval P` expands as
`∇(sphereEval P) = ∑_i (∂_i P) · ∇ x_i`. -/
public theorem mgradient_sphereEval (P : MvPolynomial (Fin (d + 1)) ℝ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    mgradient (𝓡 d)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ MvPolynomial.sphereEval P q) p =
      ∑ i : Fin (d + 1),
        MvPolynomial.sphereEval (MvPolynomial.pderiv i P) p •
          mgradient (𝓡 d) (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
            (q : EuclideanSpace ℝ (Fin (d + 1))) i) p := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [show (fun q ↦ MvPolynomial.sphereEval (C r) q) = fun _ ↦ r from funext fun _ ↦ by simp,
      mgradient_const]; simp
  | add P Q hP hQ =>
    rw [show (fun q ↦ MvPolynomial.sphereEval (P + Q) q) =
        (fun q ↦ MvPolynomial.sphereEval P q) + (fun q ↦ MvPolynomial.sphereEval Q q) from
        funext fun _ ↦ by simp,
      mgradient_add ((MvPolynomial.contMDiff_sphereEval P).mdifferentiable (by simp))
        ((MvPolynomial.contMDiff_sphereEval Q).mdifferentiable (by simp)), Pi.add_apply, hP, hQ,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [add_smul]
  | mul_X P j hP =>
    rw [show (fun q ↦ MvPolynomial.sphereEval (P * X j) q) =
        (fun q ↦ MvPolynomial.sphereEval P q) *
          (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
            (q : EuclideanSpace ℝ (Fin (d + 1))) j) from funext fun _ ↦ by simp [sphereEval_apply],
      mgradient_mul ((MvPolynomial.contMDiff_sphereEval P).mdifferentiable (by simp))
        ((contMDiff_coord_sphere j).mdifferentiable (by simp))]
    dsimp only; rw [hP, Finset.smul_sum]
    let g (i : Fin (d + 1)) := mgradient (𝓡 d)
      (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (q : EuclideanSpace ℝ (Fin (d + 1))) i) p
    have hsum : ∑ i : Fin (d + 1), MvPolynomial.sphereEval (MvPolynomial.pderiv i (P * X j)) p •
          g i = ∑ i : Fin (d + 1), (((p : EuclideanSpace ℝ (Fin (d + 1))) j •
            (MvPolynomial.sphereEval (MvPolynomial.pderiv i P) p • g i)) +
            (if j = i then MvPolynomial.sphereEval P p • g i else 0)) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [pderiv_mul, pderiv_X_eq_ite, map_add, map_mul, map_mul, add_apply,
          mul_apply, mul_apply, sphereEval_apply (X j), eval_X,
          add_smul, smul_smul, mul_comm ((p : EuclideanSpace ℝ (Fin (d + 1))) j)]
        congr 1; split_ifs <;> simp
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hsum
    exact (add_comm _ _).trans hsum.symm

/-- Inner product of the round gradients of two polynomial restrictions on `S^d`. -/
public theorem inner_mgradient_sphereEval (P Q : MvPolynomial (Fin (d + 1)) ℝ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    inner ℝ
        (mgradient (𝓡 d) (fun q ↦ MvPolynomial.sphereEval P q) p)
        (mgradient (𝓡 d) (fun q ↦ MvPolynomial.sphereEval Q q) p) =
      (∑ i : Fin (d + 1),
          MvPolynomial.sphereEval (MvPolynomial.pderiv i P) p *
            MvPolynomial.sphereEval (MvPolynomial.pderiv i Q) p) -
        (∑ i : Fin (d + 1),
          (p : EuclideanSpace ℝ (Fin (d + 1))) i *
            MvPolynomial.sphereEval (MvPolynomial.pderiv i P) p) *
        (∑ j : Fin (d + 1),
          (p : EuclideanSpace ℝ (Fin (d + 1))) j *
            MvPolynomial.sphereEval (MvPolynomial.pderiv j Q) p) := by
  rw [mgradient_sphereEval P p, mgradient_sphereEval Q p, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right, inner_mgradient_coord_sphere,
    mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Extrinsic-to-intrinsic sphere Laplacian formula for polynomials.** For every
`P ∈ ℝ[X_0, …, X_d]`, `Δ_{S^d}(P|_{S^d})` equals the restriction of
`Δ P - ∑_{i, j} X_i X_j ∂_i ∂_j P - d ∑_i X_i ∂_i P`. -/
public theorem laplaceBeltrami_sphereEval (P : MvPolynomial (Fin (d + 1)) ℝ)
    (p : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    laplaceBeltrami (𝓡 d)
        (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦ MvPolynomial.sphereEval P q) p =
      MvPolynomial.sphereEval
        (MvPolynomial.laplacian P
          - ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
              X i * X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P)
          - C (d : ℝ) * ∑ i : Fin (d + 1), X i * MvPolynomial.pderiv i P) p := by
  induction P using MvPolynomial.induction_on with
  | C r =>
    rw [show (fun q ↦ MvPolynomial.sphereEval (C r) q) = fun _ ↦ r from funext fun _ ↦ by simp,
      laplaceBeltrami_const]; simp [laplacian_C]
  | add P Q hP hQ =>
    rw [show (fun q ↦ MvPolynomial.sphereEval (P + Q) q) =
        (fun q ↦ MvPolynomial.sphereEval P q) + (fun q ↦ MvPolynomial.sphereEval Q q) from
        funext fun _ ↦ by simp,
      laplaceBeltrami_add (𝓡 d) ((MvPolynomial.contMDiff_sphereEval P).of_le (by simp))
        ((MvPolynomial.contMDiff_sphereEval Q).of_le (by simp)) p, hP, hQ]
    simp_rw [sphereEval_apply]
    simp only [map_add, map_sub, map_mul, map_sum, mul_add, Finset.sum_add_distrib]; ring
  | mul_X P k hP =>
    have hgrad : inner ℝ (mgradient (𝓡 d) (fun q ↦ MvPolynomial.sphereEval P q) p)
          (mgradient (𝓡 d) (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
            (q : EuclideanSpace ℝ (Fin (d + 1))) k) p) =
        MvPolynomial.sphereEval (MvPolynomial.pderiv k P) p -
          (p : EuclideanSpace ℝ (Fin (d + 1))) k * ∑ i : Fin (d + 1),
            (p : EuclideanSpace ℝ (Fin (d + 1))) i *
              MvPolynomial.sphereEval (MvPolynomial.pderiv i P) p := by
      rw [show (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
            (q : EuclideanSpace ℝ (Fin (d + 1))) k) = fun q ↦ MvPolynomial.sphereEval (X k) q from
            funext fun _ ↦ by simp [sphereEval_apply], inner_mgradient_sphereEval]
      simp_rw [pderiv_X_eq_ite, apply_ite (fun R ↦ MvPolynomial.sphereEval R p), map_one, map_zero,
        one_apply, zero_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]; ring
    rw [show (fun q ↦ MvPolynomial.sphereEval (P * X k) q) =
        (fun q ↦ MvPolynomial.sphereEval P q) *
          (fun q : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
            (q : EuclideanSpace ℝ (Fin (d + 1))) k) from funext fun _ ↦ by simp [sphereEval_apply],
      laplaceBeltrami_mul (𝓡 d) ((MvPolynomial.contMDiff_sphereEval P).of_le (by simp))
        ((contMDiff_coord_sphere k).of_le (by simp)) p, laplaceBeltrami_coord_sphere k p, hgrad, hP]
    have hlap : MvPolynomial.laplacian (P * X k) =
        X k * MvPolynomial.laplacian P + 2 * MvPolynomial.pderiv k P := by
      rw [laplacian_mul, laplacian_X, mul_zero, add_zero]
      simp_rw [pderiv_X_eq_ite, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ite_true]; ring
    have he1 : ∑ i : Fin (d + 1), X i * MvPolynomial.pderiv i (P * X k) =
        X k * (∑ i : Fin (d + 1), X i * MvPolynomial.pderiv i P) + X k * P := by
      trans ∑ i : Fin (d + 1), (X k * (X i * MvPolynomial.pderiv i P) +
          if k = i then X i * P else 0)
      · exact Finset.sum_congr rfl fun i _ ↦ by
          rw [pderiv_mul, pderiv_X_eq_ite, mul_add]; split_ifs <;> ring
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
    have he2 : ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          X i * X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j (P * X k)) =
        X k * (∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
            X i * X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) +
          2 * X k * (∑ i : Fin (d + 1), X i * MvPolynomial.pderiv i P) := by
      trans ∑ i : Fin (d + 1), ∑ j : Fin (d + 1),
          (X k * (X i * X j * MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) +
            (if k = i then X i * (X j * MvPolynomial.pderiv j P) else 0) +
            (if k = j then X j * (X i * MvPolynomial.pderiv i P) else 0))
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
          rw [pderiv_mul, pderiv_X_eq_ite, map_add, pderiv_mul, pderiv_X_eq_ite]
          split_ifs <;> simp <;> ring
      · simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
          ite_true]
        rw [Finset.sum_comm (f := fun i j ↦ if k = i then X i * (X j * pderiv j P) else 0)]
        simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]; ring
    rw [hlap, he1, he2]; simp_rw [sphereEval_apply]
    simp only [map_sub, map_add, map_mul, map_sum, map_ofNat, eval_C, eval_X,
      Algebra.algebraMap_self, RingHom.id_apply]; ring

end CoordinateAndPolynomials

/-! ### Section 2: Riemannian volume proportionality and coordinate reflections -/

section VolumeAndReflections

/-- The round unit sphere of a `(d + 1)`-dimensional real inner product space has positive total
Riemannian volume. -/
public theorem riemannianTotalVolume_sphere_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ}
    [Fact (Module.finrank ℝ E = d + 1)] [MeasurableSpace E] [BorelSpace E] :
    0 < riemannianTotalVolume (𝓡 d) (sphere (0 : E) 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [Fact.out (p := Module.finrank ℝ E = d + 1)]; exact Nat.succ_pos d)
  obtain ⟨u, hu⟩ := exists_norm_eq (E := E) (by norm_num : (0 : ℝ) ≤ 1)
  have : Nonempty (sphere (0 : E) 1) := ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩⟩
  exact riemannianTotalVolume_pos

private lemma isMulRightInvariant_orthogonalGroupMeasure (n : ℕ) :
    (TauCeti.orthogonalGroupMeasure n).IsMulRightInvariant := by
  refine ⟨fun h ↦ ?_⟩
  let η := TauCeti.orthogonalGroupMeasure n
  let η' := η.map (· * h)
  have hmeas : Measurable (· * h : Matrix.orthogonalGroup (Fin n) ℝ →
      Matrix.orthogonalGroup (Fin n) ℝ) := (continuous_mul_const h).measurable
  have hleft : η'.IsMulLeftInvariant := ⟨fun g ↦ by
    rw [Measure.map_map (continuous_const_mul g).measurable hmeas,
      show ((g * ·) ∘ (· * h)) = ((· * h) ∘ (g * ·)) from funext fun x ↦ (mul_assoc g x h).symm,
      ← Measure.map_map hmeas (continuous_const_mul g).measurable, map_mul_left_eq_self]⟩
  have _ : IsFiniteMeasure η' := Measure.isFiniteMeasure_map η (· * h)
  have _ : SecondCountableTopology (Matrix.orthogonalGroup (Fin n) ℝ) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  have heq : η' = Measure.haarScalarFactor η' η • η := Measure.isMulLeftInvariant_eq_smul η' η
  have hpos : η Set.univ ≠ 0 := fun h0 ↦ (TauCeti.orthogonalGroupVolume_pos n).ne' (by
    rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero])
  have hc : Measure.haarScalarFactor η' η = 1 := by
    have h1 := congrArg (fun ν : Measure _ ↦ ν Set.univ) heq
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ, _root_.smul_apply,
      ENNReal.smul_def, smul_eq_mul] at h1
    exact ENNReal.coe_injective ((ENNReal.mul_left_inj hpos (measure_ne_top η Set.univ)).mp
      (by simpa using h1 : (1 : ℝ≥0∞) * η Set.univ = _)).symm
  change η' = η; rw [heq, hc, one_smul]

/-- **Uniqueness of `O(d + 1)`-invariant finite Borel measures on `S^d`.** Every finite Borel
measure `μ` on `S^d ⊆ ℝ^{d+1}` invariant under all ambient linear isometries equals
`μ(S^d) • uniformSphereMeasure`. -/
public theorem measure_eq_smul_uniformSphereMeasure_of_isInvariant {d : ℕ}
    (μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) [IsFiniteMeasure μ]
    (hinv : ∀ e : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)),
      μ.map (e.unitSphereEquiv) = μ) :
    μ = μ Set.univ • uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  let G := Matrix.orthogonalGroup (Fin (d + 1)) ℝ
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let η : Measure G := TauCeti.orthogonalGroupMeasure (d + 1)
  have _ : η.IsMulRightInvariant := isMulRightInvariant_orthogonalGroupMeasure (d + 1)
  let act : G → S → S := fun g x ↦ (Matrix.UnitaryGroup.toLinearIsometryEquiv g).unitSphereEquiv x
  have hact_cont : Continuous (fun p : G × S ↦ act p.1 p.2) := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun p : G × S ↦
        WithLp.toLp 2 ((p.1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ).mulVec
          (p.2 : EuclideanSpace ℝ (Fin (d + 1))).ofLp) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_subtypeVal.comp continuous_fst).matrix_mulVec
        ((PiLp.continuous_ofLp 2 _).comp (continuous_subtypeVal.comp continuous_snd)))
    exact hc.congr fun p ↦ by
      simp [LinearIsometryEquiv.coe_unitSphereEquiv_apply,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  have hη_pos : η Set.univ ≠ 0 := fun h0 ↦ (TauCeti.orthogonalGroupVolume_pos (d + 1)).ne' (by
    rw [TauCeti.orthogonalGroupVolume_def, measureReal_def, h0, ENNReal.toReal_zero])
  ext A hA
  let f : S → ℝ≥0∞ := A.indicator (fun _ ↦ 1)
  have hf : Measurable f := measurable_const.indicator hA
  have hway1 : ∫⁻ g : G, ∫⁻ x : S, f (act g x) ∂μ ∂η = η Set.univ * μ A := by
    have hin (g : G) : ∫⁻ x : S, f (act g x) ∂μ = μ A := by
      have hm := (Matrix.UnitaryGroup.toLinearIsometryEquiv g).isometry_unitSphereEquiv.continuous
      rw [← lintegral_map hf hm.measurable, hinv _, lintegral_indicator hA, setLIntegral_const,
        one_mul]
    simp_rw [hin]; rw [lintegral_const, mul_comm]
  have hway2 : ∫⁻ x : S, ∫⁻ g : G, f (act g x) ∂η ∂μ =
      η Set.univ * (μ Set.univ * uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) A) := by
    have hin (x : S) : ∫⁻ g : G, f (act g x) ∂η =
        η Set.univ * uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) A := by
      obtain ⟨h, hh⟩ := TauCeti.orthogonalGroupLastColumn_surjective d x
      have hact_eq (g : G) : act g x = TauCeti.orthogonalGroupLastColumn d (g * h) := by
        apply Subtype.ext; rw [← hh]
        simp [act, LinearIsometryEquiv.coe_unitSphereEquiv_apply,
          TauCeti.coe_orthogonalGroupLastColumn]
      have hcomp : ∫⁻ g : G, f (TauCeti.orthogonalGroupLastColumn d (g * h)) ∂η =
          ∫⁻ g : G, f (TauCeti.orthogonalGroupLastColumn d g) ∂η := by
        have hm := hf.comp (TauCeti.continuous_orthogonalGroupLastColumn d).measurable
        change ∫⁻ g : G, (f ∘ TauCeti.orthogonalGroupLastColumn d) (g * h) ∂η = _
        rw [← lintegral_map (μ := η) hm (continuous_mul_const h).measurable, map_mul_right_eq_self]
        rfl
      have hσ₀ : (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere Set.univ ≠ 0 :=
        Measure.measure_univ_ne_zero.2 (Measure.toSphere_ne_zero _)
      simp_rw [hact_eq]
      rw [hcomp, ← lintegral_map hf (TauCeti.continuous_orthogonalGroupLastColumn d).measurable,
        TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure d, lintegral_indicator hA,
        setLIntegral_const, one_mul, _root_.smul_apply, smul_eq_mul, uniformSphereMeasure_def,
        _root_.smul_apply, smul_eq_mul, TauCeti.orthogonalGroupMeasure_univ_succ d,
        show (volume.toSphere Set.univ * TauCeti.orthogonalGroupMeasure d Set.univ) *
          ((volume.toSphere Set.univ)⁻¹ * volume.toSphere A) =
          (TauCeti.orthogonalGroupMeasure d Set.univ * volume.toSphere A) *
            (volume.toSphere Set.univ * (volume.toSphere Set.univ)⁻¹) by ring,
        ENNReal.mul_inv_cancel hσ₀ (measure_ne_top _ _), mul_one]
    simp_rw [hin]; rw [lintegral_const]; ring
  have hfg : Measurable (Function.uncurry fun (g : G) (x : S) ↦ f (act g x)) :=
    hf.comp hact_cont.measurable
  have hswap := lintegral_lintegral_swap (μ := η) (ν := μ) hfg.aemeasurable
  rw [hway1, hway2] at hswap; rw [_root_.smul_apply, smul_eq_mul]
  exact (ENNReal.mul_right_inj hη_pos (measure_ne_top η Set.univ)).mp hswap

/-- **Proportionality of Riemannian volume and uniform sphere measure** on the round unit
`d`-sphere: `riemannianVolume = ENNReal.ofReal (riemannianTotalVolume) • uniformSphereMeasure`. -/
public theorem riemannianVolume_sphere_eq_smul_uniformSphereMeasure {d : ℕ} :
    riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      ENNReal.ofReal
          (riemannianTotalVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) •
        uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [ofReal_riemannianTotalVolume]
  refine measure_eq_smul_uniformSphereMeasure_of_isInvariant _ fun e ↦ ?_
  rw [← LinearIsometryEquiv.coe_unitSphereRiemannianIsometry (n := d) (k := d) e]
  exact (e.unitSphereRiemannianIsometry (n := d) (k := d)).measurePreserving_riemannianVolume.map_eq

/-- Integration against `riemannianVolume` on `S^d` equals `riemannianTotalVolume` times
integration against `uniformSphereMeasure`. -/
public theorem integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    ∫ x, f x ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      riemannianTotalVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) •
        ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [riemannianVolume_sphere_eq_smul_uniformSphereMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal riemannianTotalVolume_nonneg]

/-- The Riemannian average on `S^d` equals the expectation under `uniformSphereMeasure`. -/
public theorem average_riemannianVolume_sphere_eq_uniformSphereMeasure {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → F) :
    ⨍ x, f x ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) =
      ∫ x, f x ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [average_eq, integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
    ← riemannianTotalVolume_def, smul_smul,
    inv_mul_cancel₀ (riemannianTotalVolume_sphere_pos (d := d)).ne', one_smul]

/-- Coordinate reflection `x ↦ update x i (-x i)` on `EuclideanSpace ℝ (Fin (d + 1))`. -/
public def coordReflectionLinearIsometryEquiv {d : ℕ} (i : Fin (d + 1)) :
    EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun x := WithLp.toLp 2 (Function.update x.ofLp i (-x i))
  invFun x := WithLp.toLp 2 (Function.update x.ofLp i (-x i))
  map_add' x y := by ext j; by_cases hj : j = i <;> simp [hj]; ring
  map_smul' c x := by ext j; by_cases hj : j = i <;> simp [hj]
  left_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  right_inv x := by ext j; by_cases hj : j = i <;> simp [hj]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j = i <;> simp [hj]

@[simp]
public theorem coordReflectionLinearIsometryEquiv_apply {d : ℕ} (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin (d + 1))) (j : Fin (d + 1)) :
    coordReflectionLinearIsometryEquiv i x j = if j = i then -x i else x j := by
  change Function.update x.ofLp i (-x i) j = _; by_cases hj : j = i <;> simp [hj]

@[simp]
public theorem coordReflectionLinearIsometryEquiv_self {d : ℕ} (i : Fin (d + 1))
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    coordReflectionLinearIsometryEquiv i (coordReflectionLinearIsometryEquiv i x) = x :=
  (coordReflectionLinearIsometryEquiv i).left_inv x

@[simp]
public theorem coordReflectionLinearIsometryEquiv_symm {d : ℕ} (i : Fin (d + 1)) :
    (coordReflectionLinearIsometryEquiv i).symm = coordReflectionLinearIsometryEquiv i :=
  LinearIsometryEquiv.ext fun _ ↦ (coordReflectionLinearIsometryEquiv i).injective (by simp)

/-- Coordinate reflection in the `i`-th coordinate as a Riemannian isometry of `S^d`. -/
@[expose] public def coordReflectionSphereIsometry {d : ℕ} (i : Fin (d + 1)) :
    RiemannianIsometry (𝓡 d) (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
  (coordReflectionLinearIsometryEquiv i).unitSphereRiemannianIsometry

/-- Definitional unfolding of `coordReflectionSphereIsometry`. -/
public theorem coordReflectionSphereIsometry_def {d : ℕ} (i : Fin (d + 1)) :
    coordReflectionSphereIsometry i =
      (coordReflectionLinearIsometryEquiv i).unitSphereRiemannianIsometry :=
  rfl

@[simp]
public theorem coe_coordReflectionSphereIsometry_apply {d : ℕ} (i : Fin (d + 1))
    (x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) (j : Fin (d + 1)) :
    ((coordReflectionSphereIsometry i x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
        EuclideanSpace ℝ (Fin (d + 1))) j =
      if j = i then -(x : EuclideanSpace ℝ (Fin (d + 1))) i
      else (x : EuclideanSpace ℝ (Fin (d + 1))) j := by simp [coordReflectionSphereIsometry]

@[simp]
public theorem coordReflectionSphereIsometry_symm {d : ℕ} (i : Fin (d + 1)) :
    (coordReflectionSphereIsometry i).symm = coordReflectionSphereIsometry i := by
  simp [coordReflectionSphereIsometry]

/-- **Coordinate reflection symmetry on the round sphere.** The `i`-th coordinate reflection
`coordReflectionSphereIsometry i` acts by negating coordinate `i` and preserves `riemannianVolume`,
`uniformSphereMeasure`, `mgradient`, and `laplaceBeltrami`. -/
public theorem isometry_reflection_coord_sphere {d : ℕ} (i : Fin (d + 1)) :
    (∀ x, ((coordReflectionSphereIsometry i x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
        EuclideanSpace ℝ (Fin (d + 1))).ofLp =
        Function.update (x : EuclideanSpace ℝ (Fin (d + 1))).ofLp i
          (-(x : EuclideanSpace ℝ (Fin (d + 1))) i)) ∧
    MeasurePreserving (coordReflectionSphereIsometry i)
      (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
      (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) ∧
    MeasurePreserving (coordReflectionSphereIsometry i)
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ∧
    (∀ (φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) (x),
      MDifferentiableAt (𝓡 d) 𝓘(ℝ) φ (coordReflectionSphereIsometry i x) →
        VectorField.mpullback (𝓡 d) (𝓡 d) (coordReflectionSphereIsometry i)
          (mgradient (𝓡 d) φ) x = mgradient (𝓡 d) (φ ∘ coordReflectionSphereIsometry i) x) ∧
    (∀ (φ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ) (x),
      ContMDiffAt (𝓡 d) 𝓘(ℝ) 2 φ (coordReflectionSphereIsometry i x) →
        laplaceBeltrami (𝓡 d) (φ ∘ coordReflectionSphereIsometry i) x =
        laplaceBeltrami (𝓡 d) φ (coordReflectionSphereIsometry i x)) := by
  refine ⟨fun x ↦ ?_, (coordReflectionSphereIsometry i).measurePreserving_riemannianVolume, ?_,
    fun _ _ hφ ↦ (coordReflectionSphereIsometry i).mpullback_mgradient_comp hφ,
    fun _ _ hφ ↦ (coordReflectionSphereIsometry i).laplaceBeltrami_comp hφ⟩
  · ext j
    change ((coordReflectionSphereIsometry i x : sphere _ 1) : EuclideanSpace ℝ (Fin (d + 1))) j = _
    rw [coe_coordReflectionSphereIsometry_apply]; by_cases hj : j = i <;> simp [hj]
  · refine ⟨(coordReflectionSphereIsometry i).toDiffeomorph.continuous.measurable, ?_⟩
    rw [show ⇑(coordReflectionSphereIsometry i) =
        Subtype.map (coordReflectionLinearIsometryEquiv i) (fun _ hx ↦ by simpa using hx) from
        funext fun _ ↦ Subtype.ext (by simp [coordReflectionSphereIsometry])]
    exact (coordReflectionLinearIsometryEquiv i).map_uniformSphereMeasure

end VolumeAndReflections

/-! ### Section 3: Gaussian/Gamma formula for even spherical monomial moments -/

section EvenMoments

private lemma integral_pow_two_mul_exp_neg_sq (k : ℕ) :
    ∫ t : ℝ, t ^ (2 * k) * Real.exp (-t ^ 2) = Real.Gamma ((k : ℝ) + 1 / 2) := by
  rw [show (fun t : ℝ ↦ t ^ (2 * k) * Real.exp (-t ^ 2)) =
      fun t : ℝ ↦ |t| ^ ((2 * k : ℕ) : ℝ) * Real.exp (-|t| ^ (2 : ℝ)) from funext fun t ↦ by
        rw [Real.rpow_natCast, Real.rpow_two, sq_abs, pow_mul, pow_mul, sq_abs],
    TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow two_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) (2 * k)]),
    show (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by push_cast; ring]; ring

private lemma integral_prod_pow_two_mul_exp_neg_norm_sq {d : ℕ} (a : Fin (d + 1) → ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin (d + 1)),
        (∏ j : Fin (d + 1), x j ^ (2 * a j)) * Real.exp (-‖x‖ ^ 2) =
      ∏ j : Fin (d + 1), Real.Gamma ((a j : ℝ) + 1 / 2) := by
  have hmp := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (d + 1))).symm
  rw [← hmp.integral_comp' (g := fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦
      (∏ j : Fin (d + 1), x j ^ (2 * a j)) * Real.exp (-‖x‖ ^ 2)),
    show (fun x : Fin (d + 1) → ℝ ↦ (∏ j : Fin (d + 1),
        ((MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.symm x) j ^ (2 * a j)) *
        Real.exp (-‖(MeasurableEquiv.toLp 2 (Fin (d + 1) → ℝ)).symm.symm x‖ ^ 2)) =
      fun x : Fin (d + 1) → ℝ ↦ ∏ j : Fin (d + 1), (x j ^ (2 * a j) * Real.exp (-(x j) ^ 2)) from
      funext fun x ↦ by
        simp only [MeasurableEquiv.symm_symm, MeasurableEquiv.coe_toLp]
        rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Real.exp_sum,
          ← Finset.prod_mul_distrib],
    MeasureTheory.integral_fintype_prod_volume_eq_prod
      (f := fun j (t : ℝ) ↦ t ^ (2 * a j) * Real.exp (-t ^ 2))]
  exact Finset.prod_congr rfl fun j _ ↦ integral_pow_two_mul_exp_neg_sq (a j)

/-- **Gaussian/Gamma formula for even spherical monomial moments.** For every multi-index
`a : Fin (d + 1) → ℕ`,
`∫_{S^d} ∏_j x_j^{2 a_j} dσ = (Γ((d+1)/2) / Γ((d+1)/2 + ∑_j a_j)) ∏_j (Γ(a_j + 1/2) / Γ(1/2))`. -/
public theorem integral_prod_pow_two_mul_uniformSphereMeasure {d : ℕ} (a : Fin (d + 1) → ℕ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (∏ j : Fin (d + 1), (x : EuclideanSpace ℝ (Fin (d + 1))) j ^ (2 * a j))
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      (Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) /
          Real.Gamma (((d + 1 : ℕ) : ℝ) / 2 + ∑ j : Fin (d + 1), (a j : ℝ))) *
        ∏ j : Fin (d + 1), (Real.Gamma ((a j : ℝ) + 1 / 2) / Real.Gamma (1 / 2)) := by
  let P : MvPolynomial (Fin (d + 1)) ℝ := ∏ j : Fin (d + 1), X j ^ (2 * a j)
  have hPhom : P.IsHomogeneous (∑ j : Fin (d + 1), 2 * a j) := by
    simpa [P] using IsHomogeneous.prod Finset.univ (fun j : Fin (d + 1) ↦ X j ^ (2 * a j))
      (fun j ↦ 2 * a j) fun j _ ↦ by simpa [one_mul] using (isHomogeneous_X ℝ j).pow (2 * a j)
  have hpol := MvPolynomial.integral_eval_mul_eval_mul_exp_neg_norm_sq hPhom (isHomogeneous_one _ _)
  rw [show ∫ x : EuclideanSpace ℝ (Fin (d + 1)), eval x P * eval x (1 : MvPolynomial _ ℝ) *
      Real.exp (-‖x‖ ^ 2) = ∏ j : Fin (d + 1), Real.Gamma ((a j : ℝ) + 1 / 2) by
      rw [show (fun x : EuclideanSpace ℝ (Fin (d + 1)) ↦ eval x P * eval x (1 : MvPolynomial _ ℝ) *
        Real.exp (-‖x‖ ^ 2)) = fun x ↦ (∏ j, x j ^ (2 * a j)) * Real.exp (-‖x‖ ^ 2) from
        funext fun _ ↦ by simp [P, map_prod], integral_prod_pow_two_mul_exp_neg_norm_sq],
    show ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      sphereEval P u * sphereEval (1 : MvPolynomial _ ℝ) u ∂volume.toSphere =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (∏ j, (u : EuclideanSpace ℝ (Fin (d + 1))) j ^ (2 * a j)) ∂volume.toSphere from
      integral_congr_ae (.of_forall fun _ ↦ by simp [P, sphereEval_apply, map_prod]),
    Fintype.card_fin, Nat.cast_zero, add_zero,
    show (((d + 1 : ℕ) : ℝ) + ((∑ j : Fin (d + 1), 2 * a j : ℕ) : ℝ)) / 2 =
      ((d + 1 : ℕ) : ℝ) / 2 + ∑ j : Fin (d + 1), (a j : ℝ) by
      rw [Nat.cast_sum]; simp_rw [Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum]; ring] at hpol
  have hΓd : 0 < Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hΓs : 0 < Real.Gamma (((d + 1 : ℕ) : ℝ) / 2 + ∑ j : Fin (d + 1), (a j : ℝ)) :=
    Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg (by positivity)
      (Finset.sum_nonneg fun j _ ↦ Nat.cast_nonneg (a j)))
  have hpi : ∏ _j : Fin (d + 1), Real.Gamma (1 / 2 : ℝ) = Real.pi ^ (((d + 1 : ℕ) : ℝ) / 2) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.Gamma_one_half_eq,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; congr 1; ring
  have htoSphere : ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (∏ j, (u : EuclideanSpace ℝ (Fin (d + 1))) j ^ (2 * a j)) ∂volume.toSphere =
      (∏ j : Fin (d + 1), Real.Gamma ((a j : ℝ) + 1 / 2)) /
        ((1 / 2 : ℝ) * Real.Gamma (((d + 1 : ℕ) : ℝ) / 2 + ∑ j : Fin (d + 1), (a j : ℝ))) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hΓs.ne'), mul_comm]; exact hpol.symm
  rw [uniformSphereMeasure_def, integral_smul_measure, smul_eq_mul,
    TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (by positivity), Finset.prod_div_distrib, hpi, htoSphere]
  field_simp [(Real.rpow_pos_of_pos Real.pi_pos _).ne', hΓd.ne', hΓs.ne']

private lemma integral_coord_pow_two_mul_uniformSphere {d : ℕ} (j : Fin (d + 1)) (m : ℕ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (x : EuclideanSpace ℝ (Fin (d + 1))) j ^ (2 * m)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      (Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) / Real.Gamma (((d + 1 : ℕ) : ℝ) / 2 + (m : ℝ))) *
        (Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma (1 / 2)) := by
  let a : Fin (d + 1) → ℕ := Pi.single j m
  have hΓh : Real.Gamma (2⁻¹ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have hne (k : Fin (d + 1)) (hkj : k ≠ j) : a k = 0 := Pi.single_eq_of_ne hkj _
  rw [show (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (x : EuclideanSpace ℝ (Fin (d + 1))) j ^ (2 * m)) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        ∏ k : Fin (d + 1), (x : EuclideanSpace ℝ (Fin (d + 1))) k ^ (2 * a k) from funext fun _ ↦ by
      rw [Finset.prod_eq_single j (fun k _ hkj ↦ by simp [hne k hkj]) (by simp)]; simp [a],
    integral_prod_pow_two_mul_uniformSphereMeasure a,
    Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hne k hkj]) (by simp),
    Finset.prod_eq_single j (fun k _ hkj ↦ by simp [hne k hkj, hΓh]) (by simp)]; simp [a]

private lemma integral_two_coord_pow_two_mul_uniformSphere {d : ℕ} {i j : Fin (d + 1)}
    (hij : i ≠ j) (m n : ℕ) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (x : EuclideanSpace ℝ (Fin (d + 1))) i ^ (2 * m) *
          (x : EuclideanSpace ℝ (Fin (d + 1))) j ^ (2 * n)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      (Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) /
          Real.Gamma (((d + 1 : ℕ) : ℝ) / 2 + ((m : ℝ) + (n : ℝ)))) *
        ((Real.Gamma ((m : ℝ) + 1 / 2) / Real.Gamma (1 / 2)) *
          (Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma (1 / 2))) := by
  let a : Fin (d + 1) → ℕ := Pi.single i m + Pi.single j n
  have hai : a i = m := by simp [a, Pi.single_eq_of_ne hij]
  have haj : a j = n := by simp [a, Pi.single_eq_of_ne hij.symm]
  have ha0 (k : Fin (d + 1)) (hk : k ∉ ({i, j} : Finset (Fin (d + 1)))) : a k = 0 := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [a, Pi.single_eq_of_ne hk.1, Pi.single_eq_of_ne hk.2]
  have hΓh : Real.Gamma (2⁻¹ : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [show (fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (x : EuclideanSpace ℝ (Fin (d + 1))) i ^ (2 * m) *
          (x : EuclideanSpace ℝ (Fin (d + 1))) j ^ (2 * n)) =
      fun x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        ∏ k : Fin (d + 1), (x : EuclideanSpace ℝ (Fin (d + 1))) k ^ (2 * a k) from funext fun _ ↦ by
      rw [← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset _))
        (fun k _ hk ↦ by simp [ha0 k hk]), Finset.prod_pair hij, hai, haj],
    integral_prod_pow_two_mul_uniformSphereMeasure a,
    ← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset _)) (fun k _ hk ↦ by simp [ha0 k hk]),
    ← Finset.prod_subset (Finset.subset_univ ({i, j} : Finset _))
      (fun k _ hk ↦ by simp [ha0 k hk, hΓh]),
    Finset.sum_pair hij, Finset.prod_pair hij, hai, haj]

private lemma gamma_half_one : Real.Gamma (1 + 1 / 2 : ℝ) / Real.Gamma (1 / 2 : ℝ) = 1 / 2 := by
  rw [add_comm (1 : ℝ), Real.Gamma_add_one (by norm_num)]
  field_simp [(Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).ne']

private lemma gamma_half_two : Real.Gamma (2 + 1 / 2 : ℝ) / Real.Gamma (1 / 2 : ℝ) = 3 / 4 := by
  rw [show (2 + 1 / 2 : ℝ) = (1 + 1 / 2) + 1 by ring, Real.Gamma_add_one (by norm_num),
    mul_div_assoc, gamma_half_one]; norm_num

/-- Second coordinate moment on the unit `d`-sphere: `E[x_j²] = 1 / (d + 1)`. -/
public theorem integral_coord_sq_uniformSphereMeasure {d : ℕ} (j : Fin (d + 1)) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (x : EuclideanSpace ℝ (Fin (d + 1))) j ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) = 1 / ((d : ℝ) + 1) := by
  have h := integral_coord_pow_two_mul_uniformSphere (d := d) j 1
  have hΓ : Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  simp only [mul_one, Nat.cast_one] at h
  rw [h, Real.Gamma_add_one (by positivity), gamma_half_one]; push_cast; field_simp

/-- Fourth coordinate moment on the unit `d`-sphere: `E[x_j⁴] = 3 / ((d + 1)(d + 3))`. -/
public theorem integral_coord_pow_four_uniformSphereMeasure {d : ℕ} (j : Fin (d + 1)) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (x : EuclideanSpace ℝ (Fin (d + 1))) j ^ 4
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      3 / (((d : ℝ) + 1) * ((d : ℝ) + 3)) := by
  have h := integral_coord_pow_two_mul_uniformSphere (d := d) j 2
  rw [show (2 * 2 : ℕ) = 4 by rfl, Nat.cast_ofNat] at h
  rw [h, show ((d + 1 : ℕ) : ℝ) / 2 + 2 = (((d + 1 : ℕ) : ℝ) / 2 + 1) + 1 by ring,
    Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity), gamma_half_two]
  have hΓ : Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  push_cast; field_simp; ring

/-- Mixed quadratic-quadratic moment on `S^d`: for `i ≠ j`,
`E[x_i² x_j²] = 1 / ((d + 1)(d + 3))`. -/
public theorem integral_coord_sq_mul_coord_sq_uniformSphereMeasure {d : ℕ} {i j : Fin (d + 1)}
    (hij : i ≠ j) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (x : EuclideanSpace ℝ (Fin (d + 1))) i ^ 2 * (x : EuclideanSpace ℝ (Fin (d + 1))) j ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      1 / (((d : ℝ) + 1) * ((d : ℝ) + 3)) := by
  have h := integral_two_coord_pow_two_mul_uniformSphere hij 1 1
  simp only [mul_one, Nat.cast_one] at h
  rw [h, show ((d + 1 : ℕ) : ℝ) / 2 + (1 + 1) = (((d + 1 : ℕ) : ℝ) / 2 + 1) + 1 by ring,
    Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity), gamma_half_one]
  have hΓ : Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  push_cast; field_simp; ring

/-- Mixed quartic-quadratic moment on `S^d`: for `i ≠ j`,
`E[x_i⁴ x_j²] = 3 / ((d + 1)(d + 3)(d + 5))`. -/
public theorem integral_coord_pow_four_mul_coord_sq_uniformSphereMeasure {d : ℕ} {i j : Fin (d + 1)}
    (hij : i ≠ j) :
    ∫ x : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (x : EuclideanSpace ℝ (Fin (d + 1))) i ^ 4 * (x : EuclideanSpace ℝ (Fin (d + 1))) j ^ 2
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      3 / (((d : ℝ) + 1) * ((d : ℝ) + 3) * ((d : ℝ) + 5)) := by
  have h := integral_two_coord_pow_two_mul_uniformSphere hij 2 1
  rw [show (2 * 2 : ℕ) = 4 by rfl, mul_one, Nat.cast_ofNat, Nat.cast_one] at h
  rw [h, show ((d + 1 : ℕ) : ℝ) / 2 + (2 + 1) = ((((d + 1 : ℕ) : ℝ) / 2 + 1) + 1) + 1 by ring,
    Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
    Real.Gamma_add_one (by positivity), gamma_half_two, gamma_half_one]
  have hΓ : Real.Gamma (((d + 1 : ℕ) : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  push_cast; field_simp; ring

end EvenMoments

/-! ### Section 4: Spectral Parseval and Dirichlet energy lower bound -/

section SpectralEnergy

private lemma sphere_eigenvalue_mono (d : ℕ) {k ℓ : ℕ} (hkl : k ≤ ℓ) :
    (k : ℝ) * ((k : ℝ) + (d : ℝ) - 1) ≤ (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [Nat.eq_zero_of_le_zero hkl]
  · have : (1 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    have : (k : ℝ) ≤ (ℓ : ℝ) := Nat.cast_le.mpr hkl
    nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d]

private lemma inner_toLp_uniformSphere_eq_integral {d : ℕ}
    (f g : C(sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ f,
        ContinuousMap.toLp 2 (uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) ℝ g⟫_ℝ =
      ∫ u, f u * g u ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toAEEqFun (uniformSphereMeasure _),
    g.coeFn_toAEEqFun (uniformSphereMeasure _)] with u h₁ h₂
  simp [h₁, h₂, mul_comm]

private lemma integral_sphereEval_mul_neg_laplaceBeltrami_uniformSphere {d ℓ : ℕ}
    {u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ} (hu2 : ContMDiff (𝓡 d) 𝓘(ℝ) 2 u)
    {P : MvPolynomial (Fin (d + 1)) ℝ} (hP : P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ) :
    ∫ x, MvPolynomial.sphereEval P x * (-laplaceBeltrami (𝓡 d) u x)
        ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
      ((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) *
        ∫ x, MvPolynomial.sphereEval P x * u x
          ∂uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) := by
  have hVpos : 0 < riemannianTotalVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :=
    riemannianTotalVolume_sphere_pos (d := d)
  refine mul_left_cancel₀ hVpos.ne' ?_
  have hsymm := integral_mul_laplaceBeltrami_right_eq_left
    ((contMDiff_sphereEval P).of_le (by simp)) (HasCompactSupport.of_compactSpace _) hu2
  simp_rw [laplaceBeltrami_sphereEval_of_mem_harmonicSubmodule hP] at hsymm
  rw [← smul_eq_mul, ← integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
    mul_left_comm, ← smul_eq_mul (riemannianTotalVolume (𝓡 d) _),
    ← integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure,
    show (fun x ↦ MvPolynomial.sphereEval P x * (-laplaceBeltrami (𝓡 d) u x)) =
      fun x ↦ -(MvPolynomial.sphereEval P x * laplaceBeltrami (𝓡 d) u x) from
      funext fun _ ↦ by ring, integral_neg, hsymm,
    show (fun x ↦ -((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * MvPolynomial.sphereEval P x * u x) =
      fun x ↦ -(((ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1)) * (MvPolynomial.sphereEval P x * u x)) from
      funext fun _ ↦ by ring, integral_neg, neg_neg, integral_const_mul]

private lemma hasSum_eigenvalue_le {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (b : HilbertBasis ι ℝ H) (deg : ι → ℕ) (d k : ℕ) (x y : H)
    (heig : ∀ idx, ⟪b idx, y⟫_ℝ = ((deg idx : ℝ) * ((deg idx : ℝ) + (d : ℝ) - 1)) * ⟪b idx, x⟫_ℝ)
    (hortho : ∀ idx, deg idx < k → ⟪x, b idx⟫_ℝ = 0) :
    ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)) * ⟪x, x⟫_ℝ ≤ ⟪x, y⟫_ℝ := by
  refine hasSum_le (fun idx ↦ ?_) ((b.hasSum_inner_mul_inner x x).mul_left _)
    (b.hasSum_inner_mul_inner x y)
  rw [heig idx, real_inner_comm (b idx) x]
  by_cases hlt : deg idx < k
  · simp [(real_inner_comm x (b idx)).trans (hortho idx hlt)]
  · rw [mul_left_comm (⟪b idx, x⟫_ℝ)]
    exact mul_le_mul_of_nonneg_right (sphere_eigenvalue_mono d (Nat.le_of_not_lt hlt))
      (mul_self_nonneg _)

/-- **Spectral Dirichlet energy lower bound on the round sphere.** If a smooth function
`u : S^d → ℝ` is `L²`-orthogonal to all spherical harmonics of degree `< k`, then
`k (k + d - 1) ∫_{S^d} u² dV ≤ ∫_{S^d} ‖∇ u‖² dV`. -/
public theorem le_integral_norm_sq_mgradient_sphere_of_ortho {d : ℕ}
    {u : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ}
    (hu : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ u) (k : ℕ)
    (hortho : ∀ ℓ < k, ∀ P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ ℓ,
      ∫ x, u x * MvPolynomial.sphereEval P x
        ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) = 0) :
    ((k : ℝ) * ((k : ℝ) + (d : ℝ) - 1)) *
        ∫ x, u x ^ 2
          ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) ≤
      ∫ x, ‖mgradient (𝓡 d) u x‖ ^ 2
        ∂riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
  let S := sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
  let μ : Measure S := uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  have hVpos : 0 < riemannianTotalVolume (𝓡 d) S := riemannianTotalVolume_sphere_pos (d := d)
  have hu2 : ContMDiff (𝓡 d) 𝓘(ℝ) 2 u := hu.of_le (by simp)
  have hgreen : ∫ x, ‖mgradient (𝓡 d) u x‖ ^ 2 ∂riemannianVolume (𝓡 d) S =
      ∫ x, u x * (-laplaceBeltrami (𝓡 d) u x) ∂riemannianVolume (𝓡 d) S := by
    have h1 := integral_mul_laplaceBeltrami (hu.of_le (by simp)) (.of_compactSpace u) hu2
    simp only [real_inner_self_eq_norm_sq] at h1
    rw [show (fun x : S ↦ u x * (-laplaceBeltrami (𝓡 d) u x)) =
      fun x ↦ -(u x * laplaceBeltrami (𝓡 d) u x) from funext fun _ ↦ by ring,
      integral_neg, h1, neg_neg]
  rw [hgreen, integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure (fun x ↦ u x ^ 2),
    integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure
      (fun x ↦ u x * (-laplaceBeltrami (𝓡 d) u x)),
    smul_eq_mul, smul_eq_mul, ← mul_assoc, mul_comm ((k : ℝ) * _), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hVpos.le
  let uC : C(S, ℝ) := ⟨u, hu.continuous⟩
  let LuC : C(S, ℝ) := ⟨fun x ↦ -laplaceBeltrami (𝓡 d) u x, (continuous_laplaceBeltrami hu2).neg⟩
  let uL2 : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ uC
  let LuL2 : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ LuC
  have hLu_inner : ∫ x, u x * (-laplaceBeltrami (𝓡 d) u x) ∂μ = ⟪uL2, LuL2⟫_ℝ :=
    (inner_toLp_uniformSphere_eq_integral uC LuC).symm
  rw [show ∫ x, u x ^ 2 ∂μ = ⟪uL2, uL2⟫_ℝ by
      rw [inner_toLp_uniformSphere_eq_integral]
      exact integral_congr_ae (.of_forall fun _ ↦ by simp [uC, sq]), hLu_inner]
  have hbasis (idx : Σ ℓ : ℕ, Fin (Module.finrank ℝ
      (MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ))) :
      ∃ P ∈ MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ idx.1,
        ContinuousMap.toLp 2 μ ℝ (MvPolynomial.sphereEval P) =
          MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)) idx := by
    rcases MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mp
      (MvPolynomial.sphericalHarmonicHilbertBasis_mem (σ := Fin (d + 1)) idx) with ⟨Y, hY, hYb⟩
    rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨P, hP, hPY⟩
    exact ⟨P, hP, hPY.symm ▸ hYb⟩
  refine hasSum_eigenvalue_le (MvPolynomial.sphericalHarmonicHilbertBasis (σ := Fin (d + 1)))
    Sigma.fst d k uL2 LuL2 (fun idx ↦ ?_) (fun idx hlt ↦ ?_)
  · rcases hbasis idx with ⟨P, hP, hPb⟩
    rw [← hPb, inner_toLp_uniformSphere_eq_integral, inner_toLp_uniformSphere_eq_integral]
    exact integral_sphereEval_mul_neg_laplaceBeltrami_uniformSphere hu2 hP
  · rcases hbasis idx with ⟨P, hP, hPb⟩
    rw [← hPb, inner_toLp_uniformSphere_eq_integral]
    have hV0 := hortho idx.1 hlt P hP
    rw [integral_riemannianVolume_sphere_eq_mul_uniformSphereMeasure, smul_eq_mul] at hV0
    exact (mul_eq_zero.mp hV0).resolve_left hVpos.ne'

end SpectralEnergy

end PaperLib.Geometry.Riemannian
