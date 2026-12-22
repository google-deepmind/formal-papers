/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.SubRiemannian.HorizontalConnectivity.GrushinOperator

import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Euclidean Gaussian Heat Kernels, Hamilton–Jacobi Actions, and Subelliptic Heat Kernels

Euclidean Gaussian heat kernels, quadratic Hamilton–Jacobi actions, and Lagrange-multiplier
integral representations of subelliptic heat kernels, proved under standard Lean axioms.

## Main definitions

* `Manifold.euclideanHeatKernel`: $n$-dimensional Euclidean Gaussian heat kernel.
* `Manifold.quadraticAction`: quadratic action function `h(t, x) = ‖x - x₀‖² / (2t)`.
* `Manifold.kineticHamiltonian`: kinetic Hamiltonian `H_X(x, p) = (1 / 2) * ∑ j, (p (X_j x)) ^ 2`.
* `Manifold.subellipticHeatKernel`: Lagrange-multiplier integral representation of subelliptic heat
  kernels.

## Main results

* `Manifold.euclideanHeatKernel_pos`, `Manifold.integral_euclideanHeatKernel_eq_one`,
  `Manifold.integrable_euclideanHeatKernel`, `Manifold.sumOfSquaresOp_euclideanHeatKernel`,
  `Manifold.hasDerivAt_euclideanHeatKernel`, `Manifold.deriv_euclideanHeatKernel_eq_sumOfSquaresOp`:
  positivity, unit total mass, integrability, and exact heat equation for the Euclidean Gaussian
  heat kernel.
* `Manifold.quadraticAction_eq_inv_mul`, `Manifold.quadraticAction_nonneg`,
  `Manifold.hasDerivAt_quadraticAction`, `Manifold.deriv_quadraticAction`,
  `Manifold.hasFDerivAt_quadraticAction`, `Manifold.kineticHamiltonian_nonneg`,
  `Manifold.kineticHamiltonian_eq_subRiemannianHamiltonian`,
  `Manifold.hamiltonJacobi_quadraticAction`: action scaling, derivatives, kinetic Hamiltonian
  identities, and the Hamilton–Jacobi equation.
* `Manifold.subellipticHeatKernel_eq_euclideanHeatKernel_of_eval_zero`,
  `Manifold.subellipticHeatKernel_eq_euclideanHeatKernel`,
  `Manifold.subellipticHeatKernel_stepTwo_model`: elliptic `m = n` reduction and step-two
  Gaussian multiplier evaluation.

## References

* O. Calin, D.-C. Chang, K. Furutani, and C. Iwasaki, *Heat Kernels for Elliptic and Sub-elliptic
  Operators*, Birkhäuser, 2010, doi:10.1007/978-0-8176-4995-1.
* N. T. Varopoulos, L. Saloff-Coste, and T. Coulhon, *Analysis and Geometry on Groups*, Cambridge
  University Press, 1993, doi:10.1017/cbo9780511662485.
* R. Beals, B. Gaveau, and P. C. Greiner, *Hamilton-Jacobi theory and the heat kernel on
  Heisenberg groups*, J. Math. Pures Appl. (2000), doi:10.1016/s0021-7824(00)00169-0.
* A. Sánchez-Calle, *Fundamental solutions and geometry of the sum of squares of vector fields*,
  Invent. Math. (1984), doi:10.1007/bf01388721.
* Der-Chen Chang, Ophir Frieder, Chi-Feng Hung, Hao-Ren Yao, *The Analysis from Nonlinear
  Distance Metric to Kernel-based Drug Prescription Prediction System*, arXiv:2102.02446 (2021)
  (source licensed under CC BY 4.0).

## Tags

sub-Riemannian geometry, Euclidean heat kernel, Hamilton–Jacobi equation, subelliptic heat kernel
-/

public section

open MeasureTheory

noncomputable section

namespace Manifold

/-! ### 1. Euclidean Gaussian heat kernel and heat partial differential equation -/

section GaussianHeatKernel

/-- **$n$-dimensional Euclidean Gaussian heat kernel**
`P_t(x, x₀) = (2πt)^(-n/2) exp(-‖x - x₀‖² / (2t))`. -/
@[expose]
def euclideanHeatKernel (n : ℕ) (t : ℝ) (x x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (2 * t))

/-- Definitional expansion of `Manifold.euclideanHeatKernel`. -/
theorem euclideanHeatKernel_def (n : ℕ) (t : ℝ) (x x₀ : EuclideanSpace ℝ (Fin n)) :
    euclideanHeatKernel n t x x₀ =
      (2 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (2 * t)) := rfl

/-- Evaluation formula for `Manifold.euclideanHeatKernel`. -/
@[simp, grind =]
theorem euclideanHeatKernel_apply (n : ℕ) (t : ℝ) (x x₀ : EuclideanSpace ℝ (Fin n)) :
    euclideanHeatKernel n t x x₀ =
      (2 * Real.pi * t) ^ (-(n : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (2 * t)) := rfl

private lemma euclideanHeatKernel_eq_tauCeti (n : ℕ) (t : ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    euclideanHeatKernel n t x x₀ = TauCeti.heatKernel (t / 2) (x - x₀) := by
  rw [euclideanHeatKernel_apply, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin,
    show 4 * Real.pi * (t / 2) = 2 * Real.pi * t by ring,
    show 4 * (t / 2) = 2 * t by ring]

/-- Strict positivity of `Manifold.euclideanHeatKernel` for `0 < t`. -/
theorem euclideanHeatKernel_pos {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    0 < euclideanHeatKernel n t x x₀ := by
  rw [euclideanHeatKernel_apply]
  positivity

/-- **Unit total mass of the Euclidean Gaussian heat kernel**: for all `0 < t` and
`x₀ : EuclideanSpace ℝ (Fin n)`, `∫ x, euclideanHeatKernel n t x x₀ = 1`. -/
theorem integral_euclideanHeatKernel_eq_one {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∫ x : EuclideanSpace ℝ (Fin n), euclideanHeatKernel n t x x₀ = 1 := by
  have hshift :
      (∫ x : EuclideanSpace ℝ (Fin n), euclideanHeatKernel n t x x₀) =
        ∫ x : EuclideanSpace ℝ (Fin n), TauCeti.heatKernel (t / 2) x := by
    simp_rw [euclideanHeatKernel_eq_tauCeti]
    exact integral_sub_right_eq_self (μ := volume)
      (TauCeti.heatKernel (t / 2) : EuclideanSpace ℝ (Fin n) → ℝ) x₀
  rw [hshift, TauCeti.integral_heatKernel (half_pos ht)]

/-- Integrability of `x ↦ euclideanHeatKernel n t x x₀` for `0 < t`. -/
theorem integrable_euclideanHeatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ euclideanHeatKernel n t x x₀) :=
  Integrable.of_integral_ne_zero
    (by rw [integral_euclideanHeatKernel_eq_one ht x₀]; exact one_ne_zero)

/-- Spatial sum-of-squares formula for `Manifold.euclideanHeatKernel` at `t ≠ 0`. -/
theorem sumOfSquaresOp_euclideanHeatKernel {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    sumOfSquaresOp (fun j _ ↦ EuclideanSpace.single j (1 : ℝ))
        (fun y ↦ euclideanHeatKernel n t y x₀) x =
      (‖x - x₀‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) *
        euclideanHeatKernel n t x x₀ := by
  have hK_eq : (fun y : EuclideanSpace ℝ (Fin n) ↦ euclideanHeatKernel n t y x₀) =
      fun y ↦ TauCeti.heatKernel (t / 2) (y + -x₀) :=
    funext fun y ↦ by rw [euclideanHeatKernel_eq_tauCeti, sub_eq_add_neg]
  have hK_diff : DifferentiableAt ℝ
      (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ euclideanHeatKernel n t y x₀)) x := by
    have hK2 : ContDiff ℝ 2
        (fun y : EuclideanSpace ℝ (Fin n) ↦ euclideanHeatKernel n t y x₀) := by
      rw [hK_eq]
      exact (TauCeti.contDiff_heatKernel (t / 2)).comp (contDiff_id.add contDiff_const)
    exact (hK2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x
  have htrans :
      Laplacian.laplacian (fun y : EuclideanSpace ℝ (Fin n) ↦ euclideanHeatKernel n t y x₀) x =
        Laplacian.laplacian (TauCeti.heatKernel (t / 2) : EuclideanSpace ℝ (Fin n) → ℝ)
          (x - x₀) := by
    rw [hK_eq]
    simpa [sub_eq_add_neg] using
      congrFun (TauCeti.laplacian_comp_add_right
        (TauCeti.heatKernel (t / 2) : EuclideanSpace ℝ (Fin n) → ℝ) (-x₀)) x
  rw [sumOfSquaresOp_euclideanSingle_eq_laplacian hK_diff, htrans, TauCeti.laplacian_heatKernel,
    finrank_euclideanSpace_fin, ← euclideanHeatKernel_eq_tauCeti]
  field_simp
  ring

/-- Time derivative `HasDerivAt` of `Manifold.euclideanHeatKernel` for `0 < t`. -/
theorem hasDerivAt_euclideanHeatKernel {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ euclideanHeatKernel n s x x₀)
      ((‖x - x₀‖ ^ 2 / (2 * t ^ 2) - (n : ℝ) / (2 * t)) *
        euclideanHeatKernel n t x x₀) t := by
  have hK : (fun s ↦ euclideanHeatKernel n s x x₀) =
      fun s ↦ TauCeti.heatKernel (s / 2) (x - x₀) :=
    funext fun s ↦ euclideanHeatKernel_eq_tauCeti n s x x₀
  have hcomp : HasDerivAt (fun s ↦ TauCeti.heatKernel (s / 2) (x - x₀))
      (Laplacian.laplacian (TauCeti.heatKernel (t / 2) : EuclideanSpace ℝ (Fin n) → ℝ)
          (x - x₀) * (1 / 2 : ℝ)) t := by
    simpa [Function.comp_def] using
      (TauCeti.hasDerivAt_heatKernel (half_pos ht) (x - x₀)).comp t
        ((hasDerivAt_id t).div_const 2)
  rw [hK]
  refine hcomp.congr_deriv ?_
  rw [TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin, ← euclideanHeatKernel_eq_tauCeti]
  field_simp
  ring

/-- **Euclidean heat partial differential equation**: for all `0 < t` and
`x x₀ : EuclideanSpace ℝ (Fin n)`,
`∂_t P_t(x, x₀) = Δ_e P_t(·, x₀)(x)`. -/
theorem deriv_euclideanHeatKernel_eq_sumOfSquaresOp {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ euclideanHeatKernel n s x x₀) t =
      sumOfSquaresOp (fun j _ ↦ EuclideanSpace.single j (1 : ℝ))
        (fun y ↦ euclideanHeatKernel n t y x₀) x := by
  rw [(hasDerivAt_euclideanHeatKernel ht x x₀).deriv,
    sumOfSquaresOp_euclideanHeatKernel ht.ne' x x₀]

end GaussianHeatKernel

/-! ### 2. Hamilton–Jacobi equation and subelliptic heat kernel elliptic reduction -/

section HamiltonJacobiAndSubelliptic

/-- **Quadratic action function** `h(t, x) = ‖x - x₀‖² / (2t)` on a normed group `E`. -/
@[expose]
def quadraticAction {E : Type*} [NormedAddCommGroup E] (t : ℝ) (x x₀ : E) : ℝ :=
  ‖x - x₀‖ ^ 2 / (2 * t)

/-- Definitional expansion of `Manifold.quadraticAction`. -/
theorem quadraticAction_def {E : Type*} [NormedAddCommGroup E] (t : ℝ) (x x₀ : E) :
    quadraticAction t x x₀ = ‖x - x₀‖ ^ 2 / (2 * t) := rfl

/-- Evaluation formula for `Manifold.quadraticAction`. -/
@[simp, grind =]
theorem quadraticAction_apply {E : Type*} [NormedAddCommGroup E] (t : ℝ) (x x₀ : E) :
    quadraticAction t x x₀ = ‖x - x₀‖ ^ 2 / (2 * t) := rfl

/-- **Action scaling identity** `quadraticAction t x x₀ = t⁻¹ * quadraticAction 1 x x₀`. -/
theorem quadraticAction_eq_inv_mul {E : Type*} [NormedAddCommGroup E] (t : ℝ) (x x₀ : E) :
    quadraticAction t x x₀ = t⁻¹ * quadraticAction 1 x x₀ := by
  simp only [quadraticAction_apply, mul_one]
  ring

/-- Nonnegativity of `Manifold.quadraticAction` for `0 ≤ t`. -/
theorem quadraticAction_nonneg {E : Type*} [NormedAddCommGroup E] {t : ℝ} (ht : 0 ≤ t)
    (x x₀ : E) :
    0 ≤ quadraticAction t x x₀ := by
  rw [quadraticAction_apply]
  positivity

/-- Time derivative `HasDerivAt` of `Manifold.quadraticAction` for `t ≠ 0`. -/
theorem hasDerivAt_quadraticAction {E : Type*} [NormedAddCommGroup E] {t : ℝ} (ht : t ≠ 0)
    (x x₀ : E) :
    HasDerivAt (fun s ↦ quadraticAction s x x₀) (-‖x - x₀‖ ^ 2 / (2 * t ^ 2)) t := by
  have hfun : (fun s ↦ quadraticAction s x x₀) = fun s ↦ (‖x - x₀‖ ^ 2 / 2) * s⁻¹ :=
    funext fun s ↦ by simp only [quadraticAction_apply]; ring
  rw [hfun]
  refine ((hasDerivAt_inv ht).const_mul (‖x - x₀‖ ^ 2 / 2)).congr_deriv ?_
  field_simp

/-- Time derivative `deriv` of `Manifold.quadraticAction` for `t ≠ 0`. -/
theorem deriv_quadraticAction {E : Type*} [NormedAddCommGroup E] {t : ℝ} (ht : t ≠ 0)
    (x x₀ : E) :
    deriv (fun s ↦ quadraticAction s x x₀) t = -‖x - x₀‖ ^ 2 / (2 * t ^ 2) :=
  (hasDerivAt_quadraticAction ht x x₀).deriv

/-- Spatial Fréchet derivative of `Manifold.quadraticAction` on an inner product space. -/
theorem hasFDerivAt_quadraticAction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t : ℝ) (x x₀ : E) :
    HasFDerivAt (fun y ↦ quadraticAction t y x₀) ((1 / t) • innerSL ℝ (x - x₀)) x := by
  have hsub : HasFDerivAt (fun y : E ↦ y - x₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const x₀
  have hsq : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (x - x₀)) x := by
    simpa [Function.comp_def] using (hasStrictFDerivAt_norm_sq (x - x₀)).hasFDerivAt.comp x hsub
  have hfun : (fun y : E ↦ quadraticAction t y x₀) = fun y ↦ (2 * t)⁻¹ * ‖y - x₀‖ ^ 2 :=
    funext fun y ↦ by simp only [quadraticAction_apply]; ring
  rw [hfun]
  refine (hsq.const_mul (2 * t)⁻¹).congr_fderiv ?_
  ext v
  simp only [smul_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- **Kinetic Hamiltonian** `H_X(x, p) = (1 / 2) * ∑ j, (p (X_j x)) ^ 2` for a finite family
of vector fields `X : Fin m → E → E` and covector `p : E →L[ℝ] ℝ`. -/
@[expose]
def kineticHamiltonian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (X : Fin m → E → E) (x : E) (p : E →L[ℝ] ℝ) : ℝ :=
  TauCeti.subRiemannianHamiltonian X x p

/-- Definitional expansion of `Manifold.kineticHamiltonian`. -/
theorem kineticHamiltonian_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (X : Fin m → E → E) (x : E) (p : E →L[ℝ] ℝ) :
    kineticHamiltonian X x p = (1 / 2 : ℝ) * ∑ j : Fin m, (p (X j x)) ^ 2 := rfl

/-- Evaluation formula for `Manifold.kineticHamiltonian`. -/
@[simp, grind =]
theorem kineticHamiltonian_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (X : Fin m → E → E) (x : E) (p : E →L[ℝ] ℝ) :
    kineticHamiltonian X x p = (1 / 2 : ℝ) * ∑ j : Fin m, (p (X j x)) ^ 2 := rfl

/-- Nonnegativity of `Manifold.kineticHamiltonian`. -/
theorem kineticHamiltonian_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (X : Fin m → E → E) (x : E) (p : E →L[ℝ] ℝ) :
    0 ≤ kineticHamiltonian X x p :=
  TauCeti.subRiemannianHamiltonian_nonneg X x p

/-- Bridge between `Manifold.kineticHamiltonian` and `TauCeti.subRiemannianHamiltonian`. -/
theorem kineticHamiltonian_eq_subRiemannianHamiltonian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (X : Fin m → E → E) (x : E) (p : E →L[ℝ] ℝ) :
    kineticHamiltonian X x p = TauCeti.subRiemannianHamiltonian X x p := rfl

/-- **Hamilton–Jacobi partial differential equation** for the quadratic action on
`EuclideanSpace ℝ (Fin n)`: for all `t ≠ 0` and `x x₀ : EuclideanSpace ℝ (Fin n)`,
`∂_t h(t, x) + H(x, D_x h(t, x)) = 0`. -/
theorem hamiltonJacobi_quadraticAction {n : ℕ} {t : ℝ} (ht : t ≠ 0)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    deriv (fun s ↦ quadraticAction s x x₀) t +
      kineticHamiltonian (fun j _ ↦ EuclideanSpace.single j (1 : ℝ)) x
        (fderiv ℝ (fun y ↦ quadraticAction t y x₀) x) = 0 := by
  rw [deriv_quadraticAction ht x x₀, kineticHamiltonian_apply,
    (hasFDerivAt_quadraticAction t x x₀).fderiv]
  have hsum :
      ∑ j : Fin n,
          (((1 / t) • innerSL ℝ (x - x₀)) (EuclideanSpace.single j (1 : ℝ))) ^ 2 =
        (1 / t) ^ 2 * ‖x - x₀‖ ^ 2 := by
    have hcoord : ∀ j : Fin n,
        (((1 / t) • innerSL ℝ (x - x₀)) (EuclideanSpace.single j (1 : ℝ))) ^ 2 =
          (1 / t) ^ 2 * (x j - x₀ j) ^ 2 := fun j ↦ by
      simp only [smul_apply, innerSL_apply_apply,
        EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, PiLp.sub_apply,
        smul_eq_mul]
      ring
    have hnorm : ‖x - x₀‖ ^ 2 = ∑ j : Fin n, (x j - x₀ j) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [Finset.sum_congr rfl fun j _ ↦ hcoord j, ← Finset.mul_sum, ← hnorm]
  rw [hsum]
  field_simp
  ring

/-- **Lagrange-multiplier integral representation of subelliptic heat kernels**:
`P_t^{sub}(x, x₀) = (2πt)^(-α) ∫_{ℝ^{n-m}} exp(-g(x, x₀, λ) / (2t)) V(x, x₀, λ) dλ`. -/
@[expose]
def subellipticHeatKernel (n m : ℕ) (α t : ℝ)
    (g V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (n - m)) → ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (2 * Real.pi * t) ^ (-α) *
    ∫ lam : EuclideanSpace ℝ (Fin (n - m)),
      Real.exp (-g x x₀ lam / (2 * t)) * V x x₀ lam

/-- Definitional expansion of `Manifold.subellipticHeatKernel`. -/
theorem subellipticHeatKernel_def (n m : ℕ) (α t : ℝ)
    (g V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (n - m)) → ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    subellipticHeatKernel n m α t g V x x₀ =
      (2 * Real.pi * t) ^ (-α) *
        ∫ lam : EuclideanSpace ℝ (Fin (n - m)),
          Real.exp (-g x x₀ lam / (2 * t)) * V x x₀ lam := rfl

/-- Evaluation formula for `Manifold.subellipticHeatKernel`. -/
@[simp, grind =]
theorem subellipticHeatKernel_apply (n m : ℕ) (α t : ℝ)
    (g V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (n - m)) → ℝ)
    (x x₀ : EuclideanSpace ℝ (Fin n)) :
    subellipticHeatKernel n m α t g V x x₀ =
      (2 * Real.pi * t) ^ (-α) *
        ∫ lam : EuclideanSpace ℝ (Fin (n - m)),
          Real.exp (-g x x₀ lam / (2 * t)) * V x x₀ lam := rfl

/-- **Elliptic `m = n` reduction of the subelliptic heat kernel (pointwise at `0`)**:
when `m = n`, `α = n / 2`, and `g x x₀ 0 = ‖x - x₀‖ ^ 2`, integrating over the zero-dimensional
multiplier space `EuclideanSpace ℝ (Fin (n - n))` recovers
`euclideanHeatKernel n t x x₀ * V x x₀ 0`. -/
theorem subellipticHeatKernel_eq_euclideanHeatKernel_of_eval_zero {n m : ℕ} (hmn : m = n)
    {α : ℝ} (hα : α = (n : ℝ) / 2) {t : ℝ}
    {g V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (n - m)) → ℝ}
    {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : g x x₀ 0 = ‖x - x₀‖ ^ 2) :
    subellipticHeatKernel n m α t g V x x₀ =
      euclideanHeatKernel n t x x₀ * V x x₀ 0 := by
  have hsub0 : n - m = 0 := by omega
  have hempty : IsEmpty (Fin (n - m)) := ⟨fun i ↦ Fin.elim0 (Fin.cast hsub0 i)⟩
  rw [subellipticHeatKernel_apply, volume_euclideanSpace_eq_dirac, integral_dirac, hg,
    hα, euclideanHeatKernel_apply]
  simp only [neg_div]
  ring

/-- **Elliptic `m = n` reduction of the subelliptic heat kernel**: when `m = n`, `α = n / 2`,
and `g x x₀ lam = ‖x - x₀‖ ^ 2`, integrating over the zero-dimensional multiplier space
`EuclideanSpace ℝ (Fin (n - n))` recovers `euclideanHeatKernel n t x x₀ * V x x₀ 0`. -/
theorem subellipticHeatKernel_eq_euclideanHeatKernel {n m : ℕ} (hmn : m = n)
    {α : ℝ} (hα : α = (n : ℝ) / 2) {t : ℝ}
    {g V : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin (n - m)) → ℝ}
    {x x₀ : EuclideanSpace ℝ (Fin n)}
    (hg : ∀ lam, g x x₀ lam = ‖x - x₀‖ ^ 2) :
    subellipticHeatKernel n m α t g V x x₀ =
      euclideanHeatKernel n t x x₀ * V x x₀ 0 :=
  subellipticHeatKernel_eq_euclideanHeatKernel_of_eval_zero hmn hα (hg 0)

/-- **Step-two subelliptic Gaussian multiplier evaluation** (`n = 2`, `m = 1`, `α = 1`):
integrating over the one-dimensional multiplier `lam : EuclideanSpace ℝ (Fin 1)` for
`g x x₀ lam = ‖x - x₀‖ ^ 2 + (lam 0) ^ 2` and `V = 1` reduces `(2πt)^(-1)` by `(2πt)^(1/2)`. -/
theorem subellipticHeatKernel_stepTwo_model {t : ℝ} (ht : 0 < t)
    (x x₀ : EuclideanSpace ℝ (Fin 2)) :
    subellipticHeatKernel 2 1 1 t
        (fun a b lam ↦ ‖a - b‖ ^ 2 + (lam 0) ^ 2) (fun _ _ _ ↦ 1) x x₀ =
      (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-‖x - x₀‖ ^ 2 / (2 * t)) := by
  have h2πt : 0 < 2 * Real.pi * t := by positivity
  have hsplit :
      (fun lam : EuclideanSpace ℝ (Fin 1) ↦
          Real.exp (-(‖x - x₀‖ ^ 2 + (lam 0) ^ 2) / (2 * t)) * 1) =
        fun lam : EuclideanSpace ℝ (Fin 1) ↦
          ((2 * Real.pi * t) ^ (1 / 2 : ℝ) * Real.exp (-‖x - x₀‖ ^ 2 / (2 * t))) *
            TauCeti.heatKernel (t / 2) lam := by
    ext lam
    have hnorm : ‖lam‖ ^ 2 = (lam 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Nat.cast_one, hnorm,
      show 4 * Real.pi * (t / 2) = 2 * Real.pi * t by ring,
      show 4 * (t / 2) = 2 * t by ring, mul_one]
    have hrpow : (2 * Real.pi * t) ^ (1 / 2 : ℝ) * (2 * Real.pi * t) ^ (-(1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add h2πt]
      norm_num
    calc Real.exp (-(‖x - x₀‖ ^ 2 + (lam 0) ^ 2) / (2 * t))
        = Real.exp (-‖x - x₀‖ ^ 2 / (2 * t)) * Real.exp (-(lam 0) ^ 2 / (2 * t)) := by
            rw [← Real.exp_add]
            congr 1
            ring
      _ = ((2 * Real.pi * t) ^ (1 / 2 : ℝ) * (2 * Real.pi * t) ^ (-(1 : ℝ) / 2)) *
            (Real.exp (-‖x - x₀‖ ^ 2 / (2 * t)) * Real.exp (-(lam 0) ^ 2 / (2 * t))) := by
            rw [hrpow, one_mul]
      _ = ((2 * Real.pi * t) ^ (1 / 2 : ℝ) * Real.exp (-‖x - x₀‖ ^ 2 / (2 * t))) *
            ((2 * Real.pi * t) ^ (-(1 : ℝ) / 2) * Real.exp (-(lam 0) ^ 2 / (2 * t))) := by
            ring
  rw [subellipticHeatKernel_apply, hsplit, integral_const_mul,
    TauCeti.integral_heatKernel (half_pos ht), mul_one, ← mul_assoc, ← Real.rpow_add h2πt]
  norm_num

end HamiltonJacobiAndSubelliptic

end Manifold

end
