module

public import PaperLib.Geometry.Sphere.Slerp
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Sinc
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RankOne

/-!
# Rodrigues' Exponential Formula on `so(3) → SO(3)`, Duhamel Bounds, and `SO(2)` Rotations

Singularity-free `Real.sinc`-based Rodrigues exponential theory on $\mathfrak{so}(3) \to
\mathrm{SO}(3)$, sharp Euclidean Taylor remainder and unit-constant Duhamel Lipschitz estimates,
geodesic exponential bridges to `TauCeti.Manifold.riemannianExp` on $\mathbb{S}^2$, and the
planar $\mathrm{SO}(2)$ theory on $\mathbb{S}^1$.

## Main declarations

* `Matrix.crossProductMatrix_mul_self_mulVec`, `Matrix.crossProductMatrix_pow_three`,
  `Matrix.norm_sq_crossProductMatrix_mulVec`, `Matrix.norm_crossProductMatrix_mulVec_le`:
  hat-map algebraic powers and Euclidean norm bounds.
* `Matrix.rodriguesMatrix`, `Matrix.rodriguesMatrix_def`, `Matrix.rodriguesMatrix_zero`,
  `Matrix.rodriguesMatrix_mulVec`, `Matrix.rodriguesMatrix_mulVec_self`,
  `Matrix.rodriguesMatrix_neg`, `Matrix.continuous_rodriguesMatrix`: singularity-free `Real.sinc`
  Rodrigues matrix.
* `Matrix.exp_crossProductMatrix_eq_rodriguesMatrix`, `Matrix.exp_crossProductMatrix_mulVec`,
  `Matrix.exp_crossProductMatrix_mem_SO3`,
  `Matrix.dotProduct_exp_crossProductMatrix_mulVec`, `Matrix.norm_exp_crossProductMatrix_mulVec`:
  exact matrix exponential identification and orthogonality laws.
* `Matrix.norm_exp_crossProductMatrix_sub_one_mulVec_le`,
  `Matrix.norm_exp_crossProductMatrix_sub_one_sub_mulVec_le`,
  `Matrix.norm_exp_crossProductMatrix_sub_quadratic_mulVec_le`: global order-$0, 1, 2$ Taylor
  bounds with constants $1, 1/2, 1/6$.
* `Matrix.norm_exp_crossProductMatrix_sub_mulVec_le`,
  `Matrix.norm_exp_crossProductMatrix_mulVec_sub_le`,
  `Matrix.frobNormSq_exp_crossProductMatrix_mul_sub_le_of_matrix`,
  `Matrix.frobNormSq_exp_crossProductMatrix_mul_sub_le`,
  `Matrix.norm_exp_crossProductMatrix_mul_sub_frobenius_le`,
  `Matrix.norm_exp_crossProductMatrix_sub_frobenius_le`: unit-constant Duhamel Lipschitz and
  Frobenius column-sum bounds.
* `Metric.sphereCrossTangent`, `Metric.cross_sphereCrossTangent`,
  `Metric.coe_riemannianExp_sphere_eq_exp_crossProductMatrix`,
  `Metric.coe_riemannianExp_sphere_eq_rodriguesMatrix`,
  `Metric.norm_riemannianExp_sphere_sub_le`,
  `Metric.norm_riemannianExp_sphere_same_base_sub_le`: geodesic bridge on $\mathbb{S}^2$.
* `Matrix.rotMatrix2D`, `Matrix.JFin_one_mem_so`, `Matrix.rotMatrix2D_zero`,
  `Matrix.rotMatrix2D_add`, `Matrix.rotMatrix2D_neg`,
  `Matrix.rotMatrix2D_mem_specialOrthogonalGroup`, `Matrix.norm_rotMatrix2D_mulVec`,
  `Matrix.exp_so2_eq_rotMatrix2D`, `Matrix.exp_mem_so_fin_two_eq_rotMatrix2D`,
  `Metric.sphereSignedAngle2D`, `Metric.coe_riemannianExp_circle_eq_rotMatrix2D`,
  `Metric.coe_riemannianExp_circle_eq_exp_so2`, `Metric.norm_riemannianExp_circle_sub_le`:
  planar $\mathrm{SO}(2)$ theory and $\mathbb{S}^1$ bridge over `TauCeti.JFin 1 ℝ`.
* `Matrix.rodriguesMatrix_pi_div_two_e2_mulVec_e0`,
  `Matrix.exp_crossProductMatrix_pi_div_two_e2_mulVec_e0`,
  `Matrix.rotMatrix2D_pi_div_two_mulVec_e0`, `Matrix.exp_crossProductMatrix_add_ne_mul`:
  quarter-turn and non-commutativity witnesses.

## References

* Veronika Chronholm, Tristan Pryer, *Geometry, Energy and Sensitivity in Stochastic Proton
  Dynamics*, arXiv:2509.13223 (2025) (source licensed under CC BY 4.0).
-/

public section

open Bundle Manifold Metric Module
open scoped ContDiff EuclideanSpace Manifold Matrix RealInnerProductSpace

private lemma dotProduct_self_nonneg {n : Type*} [Fintype n] (u : n → ℝ) :
    0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma norm_toLp_of_dotProduct_eq {n : Type*} [Fintype n]
    (x y : EuclideanSpace ℝ n) (h : x.ofLp ⬝ᵥ x.ofLp = y.ofLp ⬝ᵥ y.ofLp) :
    ‖x‖ = ‖y‖ := by
  have hsq : ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simpa only [dotProduct, sq] using h
  exact (sq_eq_sq₀ (norm_nonneg x) (norm_nonneg y)).1 hsq

private lemma dotProduct_mulVec_of_mem_orthogonalGroup {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q ∈ Matrix.orthogonalGroup n ℝ) (u v : n → ℝ) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ v) = u ⬝ᵥ v := by
  have hQTQ : Qᵀ * Q = 1 := hQ.1
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hQTQ,
    Matrix.vecMul_one]

private lemma half_sinc_sq_mul_sq (t : ℝ) :
    (1 / 2 : ℝ) * Real.sinc (t / 2) ^ 2 * t ^ 2 = 1 - Real.cos t := by
  have hcos2 := Real.cos_two_mul' (t / 2)
  rw [show 2 * (t / 2) = t by ring] at hcos2
  calc
    (1 / 2 : ℝ) * Real.sinc (t / 2) ^ 2 * t ^ 2
      = 2 * ((t / 2) * Real.sinc (t / 2)) ^ 2 := by ring
    _ = 2 * Real.sin (t / 2) ^ 2 := by rw [Real.mul_sinc]
    _ = 1 - Real.cos t := by linarith [Real.sin_sq_add_cos_sq (t / 2)]

/-! ### 1. Cross-Product Matrix Powers and Norm Bounds -/

namespace Matrix

section CrossProductPowers

open TauCeti

section CommRingPowers

variable {R : Type*} [CommRing R]

/-- The square of `crossProductMatrix R u` acts by `(u ⬝ᵥ v) • u - (u ⬝ᵥ u) • v`. -/
theorem crossProductMatrix_mul_self_mulVec (u v : Fin 3 → R) :
    (crossProductMatrix R u * crossProductMatrix R u) *ᵥ v = (u ⬝ᵥ v) • u - (u ⬝ᵥ u) • v := by
  rw [← Matrix.mulVec_mulVec, crossProductMatrix_mulVec, crossProductMatrix_mulVec,
    cross_cross_eq_smul_sub_smul']

/-- Cubic minimal polynomial identity for the hat map: `(û) ^ 3 = -(u ⬝ᵥ u) • û`. -/
private theorem crossProductMatrix_pow_three (u : Fin 3 → R) :
    (crossProductMatrix R u) ^ 3 = -(u ⬝ᵥ u) • crossProductMatrix R u := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun v ↦ ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, pow_three, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, crossProductMatrix_mulVec, crossProductMatrix_mulVec,
    crossProductMatrix_mulVec, cross_cross_eq_smul_sub_smul', dot_self_cross, zero_smul,
    zero_sub, Matrix.smul_mulVec, crossProductMatrix_mulVec, neg_smul]

end CommRingPowers

/-- Lagrange norm-square identity for the action of `crossProductMatrix ℝ u.ofLp`:
`‖û v‖² = ‖u‖² ‖v‖² - ⟪u, v⟫²`. -/
theorem norm_sq_crossProductMatrix_mulVec (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ((crossProductMatrix ℝ u.ofLp) *ᵥ v.ofLp)‖ ^ 2 =
      ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, crossProductMatrix_mulVec]
  have hdot : ∀ w : Fin 3 → ℝ, ∑ i : Fin 3, w i ^ 2 = w ⬝ᵥ w := fun w ↦ by
    simp [dotProduct, sq]
  rw [hdot, hdot, hdot, cross_dot_cross, dotProduct_comm v.ofLp u.ofLp, sq]

/-- Euclidean operator bound for the hat map: `‖û v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_crossProductMatrix_mulVec_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ((crossProductMatrix ℝ u.ofLp) *ᵥ v.ofLp)‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖WithLp.toLp 2 ((crossProductMatrix ℝ u.ofLp) *ᵥ v.ofLp)‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_sq_crossProductMatrix_mulVec, mul_pow]
    linarith [sq_nonneg ⟪u, v⟫]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).1 hsq

end CrossProductPowers

/-! ### 2. Singularity-Free Rodrigues Matrix -/

/-- Singularity-free Rodrigues rotation matrix associated to `u : Fin 3 → ℝ`, written globally
via `Real.sinc` with no coordinate division or branching at `u = 0`. -/
@[expose] noncomputable def rodriguesMatrix (u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sinc (Real.sqrt (u ⬝ᵥ u)) • TauCeti.crossProductMatrix ℝ u +
    ((1 / 2 : ℝ) * (Real.sinc (Real.sqrt (u ⬝ᵥ u) / 2)) ^ 2) •
      (TauCeti.crossProductMatrix ℝ u * TauCeti.crossProductMatrix ℝ u)

/-- Definitional unfolding of `Matrix.rodriguesMatrix`. -/
theorem rodriguesMatrix_def (u : Fin 3 → ℝ) :
    rodriguesMatrix u =
      1 + Real.sinc (Real.sqrt (u ⬝ᵥ u)) • TauCeti.crossProductMatrix ℝ u +
        ((1 / 2 : ℝ) * (Real.sinc (Real.sqrt (u ⬝ᵥ u) / 2)) ^ 2) •
          (TauCeti.crossProductMatrix ℝ u * TauCeti.crossProductMatrix ℝ u) :=
  (rfl)

/-- At `u = 0`, `Matrix.rodriguesMatrix 0` equals the identity matrix `1`. -/
@[simp, grind =]
theorem rodriguesMatrix_zero : rodriguesMatrix 0 = 1 := by
  simp [rodriguesMatrix_def]

private lemma one_sub_half_sinc_half_sq_mul_dot (u : Fin 3 → ℝ) :
    1 - (1 / 2 : ℝ) * Real.sinc (Real.sqrt (u ⬝ᵥ u) / 2) ^ 2 * (u ⬝ᵥ u) =
      Real.cos (Real.sqrt (u ⬝ᵥ u)) := by
  have h := half_sinc_sq_mul_sq (Real.sqrt (u ⬝ᵥ u))
  rw [Real.sq_sqrt (dotProduct_self_nonneg u)] at h
  linarith

/-- Rodrigues' vector rotation formula:
`rodriguesMatrix u *ᵥ v` equals `cos θ • v + sinc θ • (u ⨯₃ v) + (1 / 2 * sinc (θ / 2) ^ 2 *
(u ⬝ᵥ v)) • u` where `θ = Real.sqrt (u ⬝ᵥ u)`. -/
theorem rodriguesMatrix_mulVec (u v : Fin 3 → ℝ) :
    rodriguesMatrix u *ᵥ v =
      Real.cos (Real.sqrt (u ⬝ᵥ u)) • v + Real.sinc (Real.sqrt (u ⬝ᵥ u)) • (u ⨯₃ v) +
        ((1 / 2 : ℝ) * Real.sinc (Real.sqrt (u ⬝ᵥ u) / 2) ^ 2 * (u ⬝ᵥ v)) • u := by
  rw [rodriguesMatrix_def, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, TauCeti.crossProductMatrix_mulVec,
    crossProductMatrix_mul_self_mulVec, smul_sub, smul_smul, smul_smul,
    ← one_sub_half_sinc_half_sq_mul_dot u]
  module

/-- The axis vector `u` is fixed by `Matrix.rodriguesMatrix u`. -/
theorem rodriguesMatrix_mulVec_self (u : Fin 3 → ℝ) :
    rodriguesMatrix u *ᵥ u = u := by
  rw [rodriguesMatrix_mulVec, cross_self, smul_zero, add_zero, ← add_smul]
  have h1 : Real.cos (Real.sqrt (u ⬝ᵥ u)) +
      (1 / 2 : ℝ) * Real.sinc (Real.sqrt (u ⬝ᵥ u) / 2) ^ 2 * (u ⬝ᵥ u) = 1 := by
    linarith [one_sub_half_sinc_half_sq_mul_dot u]
  rw [h1, one_smul]

/-- Negating the rotation vector `u` transposes `Matrix.rodriguesMatrix u`. -/
@[simp, grind =]
theorem rodriguesMatrix_neg (u : Fin 3 → ℝ) :
    rodriguesMatrix (-u) = (rodriguesMatrix u)ᵀ := by
  rw [rodriguesMatrix_def, rodriguesMatrix_def, neg_dotProduct, dotProduct_neg, neg_neg,
    map_neg, smul_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.transpose_add,
    Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_smul,
    TauCeti.transpose_crossProductMatrix, smul_neg, Matrix.transpose_mul,
    TauCeti.transpose_crossProductMatrix, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- `Matrix.rodriguesMatrix` is globally continuous on `Fin 3 → ℝ`. -/
@[fun_prop]
theorem continuous_rodriguesMatrix : Continuous rodriguesMatrix := by
  have hdot : Continuous (fun u : Fin 3 → ℝ ↦ u ⬝ᵥ u) := by
    simp only [dotProduct, Fin.sum_univ_three]
    fun_prop
  have hθ : Continuous (fun u : Fin 3 → ℝ ↦ Real.sqrt (u ⬝ᵥ u)) := hdot.sqrt
  have hhat : Continuous (TauCeti.crossProductMatrix ℝ :
      (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) :=
    (TauCeti.crossProductMatrix ℝ).continuous_of_finiteDimensional
  have h1 : Continuous (fun u : Fin 3 → ℝ ↦
      Real.sinc (Real.sqrt (u ⬝ᵥ u)) • TauCeti.crossProductMatrix ℝ u) :=
    (Real.continuous_sinc.comp hθ).smul hhat
  have h2 : Continuous (fun u : Fin 3 → ℝ ↦
      ((1 / 2 : ℝ) * (Real.sinc (Real.sqrt (u ⬝ᵥ u) / 2)) ^ 2) •
        (TauCeti.crossProductMatrix ℝ u * TauCeti.crossProductMatrix ℝ u)) :=
    (continuous_const.mul ((Real.continuous_sinc.comp (hθ.div_const 2)).pow 2)).smul
      (hhat.mul hhat)
  rw [show rodriguesMatrix = fun u ↦ 1 + Real.sinc (Real.sqrt (u ⬝ᵥ u)) •
      TauCeti.crossProductMatrix ℝ u + ((1 / 2 : ℝ) * (Real.sinc (Real.sqrt (u ⬝ᵥ u) / 2)) ^ 2) •
      (TauCeti.crossProductMatrix ℝ u * TauCeti.crossProductMatrix ℝ u) from
    funext rodriguesMatrix_def]
  exact (continuous_const.add h1).add h2

/-! ### 3. Matrix Exponential Equals Rodrigues and Taylor Remainder Bounds -/

section MatrixODE

open scoped Matrix.Norms.Operator

private lemma exp_matrix_eq_of_ode {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (f f' : ℝ → Matrix n n ℝ)
    (hf0 : f 0 = 1)
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t)
    (hode : ∀ t : ℝ, f' t = A * f t) :
    NormedSpace.exp A = f 1 := by
  let g : ℝ → Matrix n n ℝ := fun t ↦ NormedSpace.exp (t • (-A)) * f t
  have hg : ∀ t : ℝ, HasDerivAt g 0 t := fun t ↦ by
    have hprod := (hasDerivAt_exp_smul_const (-A) t).mul (hf t)
    exact hprod.congr_deriv (by
      rw [hode t, Matrix.mul_neg, neg_mul, ← Matrix.mul_assoc, neg_add_cancel])
  have hconst : g 1 = g 0 :=
    constant_of_has_deriv_right_zero
      (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hg t).hasDerivWithinAt)
      1 (Set.right_mem_Icc.2 zero_le_one)
  have hf1 : NormedSpace.exp (-A) * f 1 = 1 := by simpa [g, hf0] using hconst
  have hcomm : Commute A (-A) := (Commute.refl A).neg_right
  calc
    NormedSpace.exp A = NormedSpace.exp A * 1 := (Matrix.mul_one _).symm
    _ = NormedSpace.exp A * (NormedSpace.exp (-A) * f 1) := by rw [hf1]
    _ = (NormedSpace.exp A * NormedSpace.exp (-A)) * f 1 := (Matrix.mul_assoc _ _ _).symm
    _ = NormedSpace.exp (A + -A) * f 1 := by rw [Matrix.exp_add_of_commute A (-A) hcomm]
    _ = f 1 := by simp

private lemma exp_crossProductMatrix_eq_rodriguesMatrix_aux (u : Fin 3 → ℝ) :
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) = rodriguesMatrix u := by
  set A := TauCeti.crossProductMatrix ℝ u
  set θ := Real.sqrt (u ⬝ᵥ u)
  let α : ℝ → ℝ := fun t ↦ t * Real.sinc (θ * t)
  let β : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * (t * Real.sinc ((θ / 2) * t)) ^ 2
  let f : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦ 1 + α t • A + β t • (A * A)
  have hα : ∀ t : ℝ, HasDerivAt α (Real.cos (θ * t)) t :=
    fun t ↦ Real.hasDerivAt_mul_sinc_mul θ t
  have hβ : ∀ t : ℝ, HasDerivAt β (α t) t := fun t ↦ by
    have h0 := ((Real.hasDerivAt_mul_sinc_mul (θ / 2) t).pow 2).const_mul (1 / 2 : ℝ)
    refine h0.congr_deriv ?_
    calc
      (1 / 2 : ℝ) * (↑2 * (t * Real.sinc ((θ / 2) * t)) ^ (2 - 1) * Real.cos ((θ / 2) * t))
        = t * (Real.cos ((θ / 2) * t) * Real.sinc ((θ / 2) * t)) := by ring
      _ = t * Real.sinc (2 * ((θ / 2) * t)) := by rw [Real.sinc_two_mul]
      _ = α t := by rw [show 2 * ((θ / 2) * t) = θ * t by ring]
  have hf : ∀ t : ℝ, HasDerivAt f (Real.cos (θ * t) • A + α t • (A * A)) t := fun t ↦ by
    have hsum := ((hasDerivAt_const t (1 : Matrix (Fin 3) (Fin 3) ℝ)).add
      ((hα t).smul_const A)).add ((hβ t).smul_const (A * A))
    exact hsum.congr_deriv (by simp only [zero_add])
  have hode : ∀ t : ℝ, Real.cos (θ * t) • A + α t • (A * A) = A * f t := fun t ↦ by
    have hcube : A * (A * A) = -(u ⬝ᵥ u) • A := by
      simpa only [pow_three, Matrix.mul_assoc] using crossProductMatrix_pow_three u
    have hcoef : 1 - β t * (u ⬝ᵥ u) = Real.cos (θ * t) := by
      have hsq : θ ^ 2 = u ⬝ᵥ u := Real.sq_sqrt (dotProduct_self_nonneg u)
      have hbt : β t * (u ⬝ᵥ u) = (1 / 2 : ℝ) * Real.sinc ((θ * t) / 2) ^ 2 * (θ * t) ^ 2 := by
        rw [← hsq]; simp only [β]; ring_nf
      rw [hbt, half_sinc_sq_mul_sq (θ * t), sub_sub_cancel]
    rw [← hcoef, sub_smul, one_smul]
    calc
      A - (β t * (u ⬝ᵥ u)) • A + α t • (A * A)
        = A + α t • (A * A) + β t • (-(u ⬝ᵥ u) • A) := by module
      _ = A * f t := by
          simp only [f, ← hcube, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul]
  calc
    NormedSpace.exp A = f 1 :=
      exp_matrix_eq_of_ode A f _ (by simp [f, α, β]) hf hode
    _ = rodriguesMatrix u := by simp [f, α, β, rodriguesMatrix_def, A, θ]

end MatrixODE

/-- Exact matrix exponential identity on `so(3)`:
`NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) = rodriguesMatrix u`. -/
theorem exp_crossProductMatrix_eq_rodriguesMatrix (u : Fin 3 → ℝ) :
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) = rodriguesMatrix u :=
  exp_crossProductMatrix_eq_rodriguesMatrix_aux u

/-- Rodrigues' vector action formula for `NormedSpace.exp (TauCeti.crossProductMatrix ℝ u)`. -/
theorem exp_crossProductMatrix_mulVec (u v : Fin 3 → ℝ) :
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) *ᵥ v =
      Real.cos (Real.sqrt (u ⬝ᵥ u)) • v + Real.sinc (Real.sqrt (u ⬝ᵥ u)) • (u ⨯₃ v) +
        ((1 / 2 : ℝ) * Real.sinc (Real.sqrt (u ⬝ᵥ u) / 2) ^ 2 * (u ⬝ᵥ v)) • u := by
  rw [exp_crossProductMatrix_eq_rodriguesMatrix, rodriguesMatrix_mulVec]

/-- Every matrix exponential `NormedSpace.exp (TauCeti.crossProductMatrix ℝ u)` lies in
`Matrix.specialOrthogonalGroup (Fin 3) ℝ`. -/
theorem exp_crossProductMatrix_mem_SO3 (u : Fin 3 → ℝ) :
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _ (TauCeti.crossProductMatrix_mem_so u)

/-- `NormedSpace.exp (TauCeti.crossProductMatrix ℝ u)` preserves the Euclidean dot product. -/
theorem dotProduct_exp_crossProductMatrix_mulVec (u v w : Fin 3 → ℝ) :
    (NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) *ᵥ v) ⬝ᵥ
        (NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) *ᵥ w) =
      v ⬝ᵥ w :=
  dotProduct_mulVec_of_mem_orthogonalGroup (exp_crossProductMatrix_mem_SO3 u).1
    v w

/-- `NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp)` preserves the Euclidean `L²` norm. -/
theorem norm_exp_crossProductMatrix_mulVec (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp)) *ᵥ v.ofLp)‖ =
      ‖v‖ :=
  norm_toLp_of_dotProduct_eq _ v (dotProduct_exp_crossProductMatrix_mulVec u.ofLp v.ofLp v.ofLp)

private lemma norm_toLp_of_le_sq {u x : EuclideanSpace ℝ (Fin 3)} {c₁ c₂ B : ℝ} (hB : 0 ≤ B)
    (hbound : (c₁ * ‖u‖) ^ 2 + (c₂ * ‖u‖ ^ 2) ^ 2 ≤ B ^ 2) :
    ‖WithLp.toLp 2 ((c₁ • TauCeti.crossProductMatrix ℝ u.ofLp +
        c₂ • (TauCeti.crossProductMatrix ℝ u.ofLp * TauCeti.crossProductMatrix ℝ u.ofLp)) *ᵥ
          x.ofLp)‖ ≤ B * ‖x‖ := by
  set A := TauCeti.crossProductMatrix ℝ u.ofLp
  by_cases hu : ‖u‖ = 0
  · have hu0 : u = 0 := norm_eq_zero.1 hu
    subst hu0
    simpa [A] using mul_nonneg hB (norm_nonneg x)
  · let w₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (u.ofLp ⨯₃ x.ofLp)
    let w₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (u.ofLp ⨯₃ (u.ofLp ⨯₃ x.ofLp))
    have hvec : WithLp.toLp 2 ((c₁ • A + c₂ • (A * A)) *ᵥ x.ofLp) = c₁ • w₁ + c₂ • w₂ := by
      ext i
      simp [A, w₁, w₂, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        TauCeti.crossProductMatrix_mulVec]
    have horth : ⟪w₁, w₂⟫ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp only [w₁, w₂, star_trivial,
        dotProduct_comm (u.ofLp ⨯₃ (u.ofLp ⨯₃ x.ofLp)), dot_cross_self]
    have hsmul_orth : ⟪c₁ • w₁, c₂ • w₂⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_smul_right, horth, mul_zero, mul_zero]
    have hw2 : ‖w₂‖ ^ 2 = ‖u‖ ^ 2 * ‖w₁‖ ^ 2 := by
      have hw2' : w₂ = WithLp.toLp 2 (A *ᵥ w₁.ofLp) := by
        ext i; simp [A, w₁, w₂, TauCeti.crossProductMatrix_mulVec]
      have huw1 : ⟪u, w₁⟫ = 0 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [w₁, dotProduct_comm, dot_self_cross]
      rw [hw2', norm_sq_crossProductMatrix_mulVec, huw1]
      ring
    have hw1 : ‖w₁‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖x‖ ^ 2 := by
      have hw1' : w₁ = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
        ext i; simp [A, w₁, TauCeti.crossProductMatrix_mulVec]
      rw [hw1', norm_sq_crossProductMatrix_mulVec]
      linarith [sq_nonneg ⟪u, x⟫]
    have hpyth : ‖c₁ • w₁ + c₂ • w₂‖ ^ 2 = (c₁ ^ 2 + c₂ ^ 2 * ‖u‖ ^ 2) * ‖w₁‖ ^ 2 := by
      rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hsmul_orth, ← sq, ← sq,
        norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
        hw2]
      ring
    have hu_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_ne_zero hu
    have hmul : ‖u‖ ^ 2 * ‖c₁ • w₁ + c₂ • w₂‖ ^ 2 ≤ ‖u‖ ^ 2 * (B * ‖x‖) ^ 2 := by
      calc
        ‖u‖ ^ 2 * ‖c₁ • w₁ + c₂ • w₂‖ ^ 2
          = ((c₁ * ‖u‖) ^ 2 + (c₂ * ‖u‖ ^ 2) ^ 2) * ‖w₁‖ ^ 2 := by rw [hpyth]; ring
        _ ≤ ((c₁ * ‖u‖) ^ 2 + (c₂ * ‖u‖ ^ 2) ^ 2) * (‖u‖ ^ 2 * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hw1 (by positivity)
        _ ≤ B ^ 2 * (‖u‖ ^ 2 * ‖x‖ ^ 2) := mul_le_mul_of_nonneg_right hbound (by positivity)
        _ = ‖u‖ ^ 2 * (B * ‖x‖) ^ 2 := by ring
    rw [hvec]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))).1
      (le_of_mul_le_mul_left hmul hu_pos)

private lemma norm_eq_sqrt_dotProduct (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ = Real.sqrt (u.ofLp ⬝ᵥ u.ofLp) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

private lemma sin_sub_self_sq_add_one_sub_cos_sq_le {t : ℝ} (ht : 0 ≤ t) :
    (Real.sin t - t) ^ 2 + (1 - Real.cos t) ^ 2 ≤ (t ^ 2 / 2) ^ 2 := by
  let h : ℝ → ℝ := fun s ↦ (s ^ 2 / 2) ^ 2 - ((Real.sin s - s) ^ 2 + (1 - Real.cos s) ^ 2)
  have hderiv : ∀ s : ℝ, HasDerivAt h (2 * s * (s ^ 2 / 2 - (1 - Real.cos s))) s := fun s ↦ by
    have h1 := (((hasDerivAt_id s).fun_pow 2).div_const 2).fun_pow 2
    have h2 := ((Real.hasDerivAt_sin s).fun_sub (hasDerivAt_id s)).fun_pow 2
    have h3 := ((hasDerivAt_const s 1).fun_sub (Real.hasDerivAt_cos s)).fun_pow 2
    exact (h1.fun_sub (h2.fun_add h3)).congr_deriv (by dsimp; ring)
  have hnonneg : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      0 ≤ 2 * s * (s ^ 2 / 2 - (1 - Real.cos s)) := fun s hs ↦ by
    rw [interior_Ici] at hs
    have hsin : Real.sin (s / 2) ^ 2 ≤ (s / 2) ^ 2 := by
      simpa [sq_abs] using sq_le_sq' (neg_le_of_abs_le Real.abs_sin_le_abs)
        (le_of_abs_le Real.abs_sin_le_abs)
    have h1mc : 1 - Real.cos s ≤ s ^ 2 / 2 := by
      have hm : 2 * Real.sin (s / 2) ^ 2 = (1 / 2 : ℝ) * Real.sinc (s / 2) ^ 2 * s ^ 2 := by
        calc 2 * Real.sin (s / 2) ^ 2
            = 2 * ((s / 2) * Real.sinc (s / 2)) ^ 2 := by rw [Real.mul_sinc]
          _ = _ := by ring
      rw [← half_sinc_sq_mul_sq s, ← hm]
      linarith
    exact mul_nonneg (mul_nonneg two_pos.le hs.le) (sub_nonneg.2 h1mc)
  have hmono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) hnonneg
  have h0 : h 0 = 0 := by simp [h]
  have hle := hmono (Set.mem_Ici.2 le_rfl) ht ht
  rw [h0] at hle
  exact sub_nonneg.1 hle

private lemma sin_sub_self_sq_add_quad_rem_sq_le {t : ℝ} (ht : 0 ≤ t) :
    (Real.sin t - t) ^ 2 + (1 - Real.cos t - t ^ 2 / 2) ^ 2 ≤ (t ^ 3 / 6) ^ 2 := by
  let h : ℝ → ℝ :=
    fun s ↦ (s ^ 3 / 6) ^ 2 - ((Real.sin s - s) ^ 2 + (1 - Real.cos s - s ^ 2 / 2) ^ 2)
  have hderiv : ∀ s : ℝ, HasDerivAt h (s ^ 2 * (s ^ 3 / 6 - (s - Real.sin s))) s := fun s ↦ by
    have h1 := (((hasDerivAt_id s).fun_pow 3).div_const 6).fun_pow 2
    have h2 := ((Real.hasDerivAt_sin s).fun_sub (hasDerivAt_id s)).fun_pow 2
    have h3 := (((hasDerivAt_const s 1).fun_sub (Real.hasDerivAt_cos s)).fun_sub
      (((hasDerivAt_id s).fun_pow 2).div_const 2)).fun_pow 2
    exact (h1.fun_sub (h2.fun_add h3)).congr_deriv (by dsimp; ring)
  have hnonneg : ∀ s ∈ interior (Set.Ici (0 : ℝ)),
      0 ≤ s ^ 2 * (s ^ 3 / 6 - (s - Real.sin s)) := fun s hs ↦ by
    rw [interior_Ici] at hs
    have hsinc : 1 - Real.sinc s ≤ s ^ 2 / 6 := by
      have habs := Real.abs_sinc_sub_one_le s
      rw [abs_sub_comm] at habs
      exact le_of_abs_le habs
    have hsin_le : s - Real.sin s ≤ s ^ 3 / 6 := by
      have hm := mul_le_mul_of_nonneg_left hsinc hs.le
      rw [mul_sub, mul_one, Real.mul_sinc] at hm
      linarith
    exact mul_nonneg (sq_nonneg s) (sub_nonneg.2 hsin_le)
  have hmono : MonotoneOn h (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun s _ ↦ (hderiv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hderiv s).hasDerivWithinAt) hnonneg
  have h0 : h 0 = 0 := by simp [h]
  have hle := hmono (Set.mem_Ici.2 le_rfl) ht ht
  rw [h0] at hle
  exact sub_nonneg.1 hle

/-- Global order-$0$ Taylor bound on `so(3)`: `‖(exp(û) - I) x‖ ≤ ‖u‖ * ‖x‖`. -/
theorem norm_exp_crossProductMatrix_sub_one_mulVec_le (u x : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) - 1) *ᵥ x.ofLp)‖ ≤
      ‖u‖ * ‖x‖ := by
  have hexp : NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) - 1 =
      Real.sinc ‖u‖ • TauCeti.crossProductMatrix ℝ u.ofLp +
        ((1 / 2 : ℝ) * Real.sinc (‖u‖ / 2) ^ 2) •
          (TauCeti.crossProductMatrix ℝ u.ofLp * TauCeti.crossProductMatrix ℝ u.ofLp) := by
    rw [exp_crossProductMatrix_eq_rodriguesMatrix, rodriguesMatrix_def, ← norm_eq_sqrt_dotProduct u]
    abel
  rw [hexp]
  refine norm_toLp_of_le_sq (norm_nonneg u) ?_
  rw [show Real.sinc ‖u‖ * ‖u‖ = Real.sin ‖u‖ by rw [mul_comm, Real.mul_sinc],
    half_sinc_sq_mul_sq ‖u‖]
  have hsin_sq : Real.sin (‖u‖ / 2) ^ 2 ≤ (‖u‖ / 2) ^ 2 := by
    simpa [sq_abs] using sq_le_sq' (neg_le_of_abs_le Real.abs_sin_le_abs)
      (le_of_abs_le Real.abs_sin_le_abs)
  have hcos2 := Real.cos_two_mul' (‖u‖ / 2)
  rw [show 2 * (‖u‖ / 2) = ‖u‖ by ring] at hcos2
  have htrig : Real.sin ‖u‖ ^ 2 + (1 - Real.cos ‖u‖) ^ 2 = 4 * Real.sin (‖u‖ / 2) ^ 2 := by
    nlinarith [Real.sin_sq_add_cos_sq ‖u‖, Real.sin_sq_add_cos_sq (‖u‖ / 2)]
  rw [htrig]
  linarith

/-- Global order-$1$ Taylor bound on `so(3)`: `‖(exp(û) - (I + û)) x‖ ≤ ‖u‖² * ‖x‖ / 2`. -/
theorem norm_exp_crossProductMatrix_sub_one_sub_mulVec_le (u x : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        (1 + TauCeti.crossProductMatrix ℝ u.ofLp)) *ᵥ x.ofLp)‖ ≤
      ‖u‖ ^ 2 * ‖x‖ / 2 := by
  have hexp : NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        (1 + TauCeti.crossProductMatrix ℝ u.ofLp) =
      (Real.sinc ‖u‖ - 1) • TauCeti.crossProductMatrix ℝ u.ofLp +
        ((1 / 2 : ℝ) * Real.sinc (‖u‖ / 2) ^ 2) •
          (TauCeti.crossProductMatrix ℝ u.ofLp * TauCeti.crossProductMatrix ℝ u.ofLp) := by
    rw [exp_crossProductMatrix_eq_rodriguesMatrix, rodriguesMatrix_def, ← norm_eq_sqrt_dotProduct u,
      sub_smul, one_smul]
    abel
  rw [hexp, show ‖u‖ ^ 2 * ‖x‖ / 2 = (‖u‖ ^ 2 / 2) * ‖x‖ by ring]
  refine norm_toLp_of_le_sq (by positivity) ?_
  rw [show (Real.sinc ‖u‖ - 1) * ‖u‖ = Real.sin ‖u‖ - ‖u‖ by
    rw [sub_mul, one_mul, mul_comm, Real.mul_sinc], half_sinc_sq_mul_sq ‖u‖]
  exact sin_sub_self_sq_add_one_sub_cos_sq_le (norm_nonneg u)

/-- Global order-$2$ Taylor bound on `so(3)`:
`‖(exp(û) - (I + û + (1 / 2) • û²)) x‖ ≤ ‖u‖³ * ‖x‖ / 6`. -/
theorem norm_exp_crossProductMatrix_sub_quadratic_mulVec_le (u x : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        (1 + TauCeti.crossProductMatrix ℝ u.ofLp +
          (1 / 2 : ℝ) •
            (TauCeti.crossProductMatrix ℝ u.ofLp * TauCeti.crossProductMatrix ℝ u.ofLp))) *ᵥ
          x.ofLp)‖ ≤
      ‖u‖ ^ 3 * ‖x‖ / 6 := by
  have hexp : NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        (1 + TauCeti.crossProductMatrix ℝ u.ofLp +
          (1 / 2 : ℝ) •
            (TauCeti.crossProductMatrix ℝ u.ofLp * TauCeti.crossProductMatrix ℝ u.ofLp)) =
      (Real.sinc ‖u‖ - 1) • TauCeti.crossProductMatrix ℝ u.ofLp +
        ((1 / 2 : ℝ) * (Real.sinc (‖u‖ / 2) ^ 2 - 1)) •
          (TauCeti.crossProductMatrix ℝ u.ofLp * TauCeti.crossProductMatrix ℝ u.ofLp) := by
    rw [exp_crossProductMatrix_eq_rodriguesMatrix, rodriguesMatrix_def, ← norm_eq_sqrt_dotProduct u,
      sub_smul, one_smul, mul_sub, mul_one, sub_smul]
    abel
  rw [hexp, show ‖u‖ ^ 3 * ‖x‖ / 6 = (‖u‖ ^ 3 / 6) * ‖x‖ by ring]
  refine norm_toLp_of_le_sq (by positivity) ?_
  rw [show (Real.sinc ‖u‖ - 1) * ‖u‖ = Real.sin ‖u‖ - ‖u‖ by
    rw [sub_mul, one_mul, mul_comm, Real.mul_sinc],
    show (1 / 2 : ℝ) * (Real.sinc (‖u‖ / 2) ^ 2 - 1) * ‖u‖ ^ 2 =
      (1 / 2 : ℝ) * Real.sinc (‖u‖ / 2) ^ 2 * ‖u‖ ^ 2 - ‖u‖ ^ 2 / 2 by ring,
    half_sinc_sq_mul_sq ‖u‖]
  exact sin_sub_self_sq_add_quad_rem_sq_le (norm_nonneg u)

/-! ### 4. Global Unit-Constant Duhamel Lipschitz and Frobenius Bounds -/

section DuhamelAux

open scoped Matrix.Norms.Operator

private lemma norm_exp_crossProductMatrix_sub_mulVec_le_aux (u v y : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) *ᵥ y.ofLp)‖ ≤
      ‖u - v‖ * ‖y‖ := by
  set A := TauCeti.crossProductMatrix ℝ u.ofLp
  set B := TauCeti.crossProductMatrix ℝ v.ofLp
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun M ↦ WithLp.toLp 2 (M *ᵥ y.ofLp)
      map_add' := fun M N ↦ by ext i; simp [Matrix.add_mulVec]
      map_smul' := fun c M ↦ by ext i; simp [Matrix.smul_mulVec]
      cont := by
        change Continuous (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ WithLp.toLp 2 (M *ᵥ y.ofLp))
        exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (by fun_prop) }
  let φ : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ L (NormedSpace.exp ((1 - s) • B) * NormedSpace.exp (s • A))
  let φ' : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ L (NormedSpace.exp ((1 - s) • B) * (A - B) * NormedSpace.exp (s • A))
  have hderiv : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    have hB : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp ((1 - t) • B))
        (-(NormedSpace.exp ((1 - s) • B) * B)) s := by
      have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) s := by
        simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
      exact ((hasDerivAt_exp_smul_const B (1 - s)).scomp s hsub).congr_deriv
        (by rw [neg_one_smul]; rfl)
    have hM := hB.mul (hasDerivAt_exp_smul_const' A s)
    refine (L.hasFDerivAt.comp_hasDerivAt s hM).congr_deriv ?_
    change L (-(NormedSpace.exp ((1 - s) • B) * B) * NormedSpace.exp (s • A) +
      NormedSpace.exp ((1 - s) • B) * (A * NormedSpace.exp (s • A))) = φ' s
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, neg_mul]
    simp only [Matrix.mul_assoc]
    abel
  have hbound : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖φ' s‖ ≤ ‖u - v‖ * ‖y‖ := fun s _ ↦ by
    have h1 : φ' s = WithLp.toLp 2
        (NormedSpace.exp (TauCeti.crossProductMatrix ℝ ((1 - s) • v.ofLp)) *ᵥ
          ((TauCeti.crossProductMatrix ℝ (u - v).ofLp) *ᵥ
            (NormedSpace.exp (TauCeti.crossProductMatrix ℝ (s • u.ofLp)) *ᵥ y.ofLp))) := by
      ext i
      simp only [φ', L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mul_assoc, ← Matrix.mulVec_mulVec, map_smul]
      rw [← map_sub (TauCeti.crossProductMatrix ℝ) u.ofLp v.ofLp]
      rfl
    rw [h1, norm_exp_crossProductMatrix_mulVec (WithLp.toLp 2 ((1 - s) • v.ofLp)) _]
    have hstep := norm_crossProductMatrix_mulVec_le (u - v)
      (WithLp.toLp 2 (NormedSpace.exp (TauCeti.crossProductMatrix ℝ (s • u.ofLp)) *ᵥ y.ofLp))
    rwa [norm_exp_crossProductMatrix_mulVec (WithLp.toLp 2 (s • u.ofLp)) y] at hstep
  have hmvt := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun s _ ↦ (hderiv s).hasDerivWithinAt) hbound
  have hsub : φ 1 - φ 0 = WithLp.toLp 2 ((NormedSpace.exp A - NormedSpace.exp B) *ᵥ y.ofLp) := by
    ext i
    simp [φ, L, Matrix.sub_mulVec]
  rwa [hsub] at hmvt

end DuhamelAux

/-- Global unit-constant Duhamel difference bound on `so(3)`:
`‖(exp(û) - exp(v̂)) y‖ ≤ ‖u - v‖ * ‖y‖`. -/
theorem norm_exp_crossProductMatrix_sub_mulVec_le (u v y : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) *ᵥ y.ofLp)‖ ≤
      ‖u - v‖ * ‖y‖ :=
  norm_exp_crossProductMatrix_sub_mulVec_le_aux u v y

/-- Joint global unit-constant Duhamel Lipschitz bound on `so(3)`:
`‖exp(û) x - exp(v̂) y‖ ≤ ‖x - y‖ + ‖u - v‖ * ‖y‖`. -/
theorem norm_exp_crossProductMatrix_mulVec_sub_le (u v x y : EuclideanSpace ℝ (Fin 3)) :
    ‖WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp)) *ᵥ x.ofLp) -
        WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) *ᵥ y.ofLp)‖ ≤
      ‖x - y‖ + ‖u - v‖ * ‖y‖ := by
  have hsplit :
      WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp)) *ᵥ x.ofLp) -
          WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) *ᵥ y.ofLp) =
        WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp)) *ᵥ (x - y).ofLp) +
          WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
            NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) *ᵥ y.ofLp) := by
    ext i
    simp [Matrix.mulVec_sub, Matrix.sub_mulVec]
  rw [hsplit]
  have h1 := norm_add_le
    (WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp)) *ᵥ (x - y).ofLp))
    (WithLp.toLp 2 ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
      NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) *ᵥ y.ofLp))
  rw [norm_exp_crossProductMatrix_mulVec u (x - y)] at h1
  linarith [norm_exp_crossProductMatrix_sub_mulVec_le u v y]

/-- Squared Frobenius bound for `(exp(û) - exp(v̂)) * S` with an arbitrary matrix `S`:
`‖(exp(û) - exp(v̂)) * S‖_F² ≤ ((u - v) ⬝ᵥ (u - v)) * ‖S‖_F²`. -/
theorem frobNormSq_exp_crossProductMatrix_mul_sub_le_of_matrix (u v : Fin 3 → ℝ)
    (S : Matrix (Fin 3) (Fin 3) ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3,
        (((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) -
          NormedSpace.exp (TauCeti.crossProductMatrix ℝ v)) * S) i j) ^ 2 ≤
      ((u - v) ⬝ᵥ (u - v)) * (∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2) := by
  let M := NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) -
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ v)
  have hcol (j : Fin 3) :
      ∑ i : Fin 3, ((M * S) i j) ^ 2 ≤ ((u - v) ⬝ᵥ (u - v)) * ∑ i : Fin 3, (S i j) ^ 2 := by
    let col : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i ↦ S i j)
    have hmul : WithLp.toLp 2 (M *ᵥ col.ofLp) = WithLp.toLp 2 (fun i ↦ (M * S) i j) := by
      ext i; simp [col, Matrix.mulVec, Matrix.mul_apply, dotProduct]
    have hle := norm_exp_crossProductMatrix_sub_mulVec_le (WithLp.toLp 2 u) (WithLp.toLp 2 v) col
    have hsq := (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 hle
    rw [hmul, mul_pow, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq] at hsq
    have hdot : ∑ i : Fin 3, (WithLp.toLp 2 u - WithLp.toLp 2 v) i ^ 2 = (u - v) ⬝ᵥ (u - v) := by
      simp [dotProduct, sq]
    simpa only [WithLp.ofLp_toLp, col, hdot] using hsq
  calc
    ∑ i : Fin 3, ∑ j : Fin 3, ((M * S) i j) ^ 2
      = ∑ j : Fin 3, ∑ i : Fin 3, ((M * S) i j) ^ 2 := Finset.sum_comm
    _ ≤ ∑ j : Fin 3, ((u - v) ⬝ᵥ (u - v)) * ∑ i : Fin 3, (S i j) ^ 2 :=
      Finset.sum_le_sum fun j _ ↦ hcol j
    _ = ((u - v) ⬝ᵥ (u - v)) * ∑ j : Fin 3, ∑ i : Fin 3, (S i j) ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    _ = ((u - v) ⬝ᵥ (u - v)) * ∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2 := by rw [Finset.sum_comm]

/-- Squared Frobenius bound for `(exp(û) - exp(v̂)) * S` when `S ∈ O(3)`:
`‖(exp(û) - exp(v̂)) * S‖_F² ≤ 3 * ((u - v) ⬝ᵥ (u - v))`. -/
theorem frobNormSq_exp_crossProductMatrix_mul_sub_le (u v : Fin 3 → ℝ)
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ∑ i : Fin 3, ∑ j : Fin 3,
        (((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) -
          NormedSpace.exp (TauCeti.crossProductMatrix ℝ v)) * S) i j) ^ 2 ≤
      3 * ((u - v) ⬝ᵥ (u - v)) := by
  have hS_sq : ∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2 = 3 := by
    have hST : Sᵀ * S = 1 := hS.1
    have hcol (j : Fin 3) : ∑ i : Fin 3, (S i j) ^ 2 = 1 := by
      simpa [Matrix.mul_apply, sq] using congrFun (congrFun hST j) j
    calc
      ∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2 = ∑ j : Fin 3, ∑ i : Fin 3, (S i j) ^ 2 :=
        Finset.sum_comm
      _ = ∑ _j : Fin 3, (1 : ℝ) := Finset.sum_congr rfl fun j _ ↦ hcol j
      _ = 3 := by simp
  calc
    ∑ i : Fin 3, ∑ j : Fin 3,
        (((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u) -
          NormedSpace.exp (TauCeti.crossProductMatrix ℝ v)) * S) i j) ^ 2
      ≤ ((u - v) ⬝ᵥ (u - v)) * (∑ i : Fin 3, ∑ j : Fin 3, (S i j) ^ 2) :=
        frobNormSq_exp_crossProductMatrix_mul_sub_le_of_matrix u v S
    _ = 3 * ((u - v) ⬝ᵥ (u - v)) := by rw [hS_sq, mul_comm]

section FrobeniusAux

open scoped Matrix.Norms.Frobenius

private lemma norm_exp_crossProductMatrix_mul_sub_frobenius_le_aux
    (u v : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ‖(NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) * S‖ ≤
      Real.sqrt 3 * ‖u - v‖ := by
  have hsq :
      ‖(NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) * S‖ ^ 2 ≤
      (Real.sqrt 3 * ‖u - v‖) ^ 2 := by
    have hnorm := Matrix.frobenius_norm_def
      ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) * S)
    have hsum_nonneg : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3,
        ‖((NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
          NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) * S) i j‖ ^ (2 : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [hnorm, ← Real.sqrt_eq_rpow, Real.sq_sqrt hsum_nonneg, mul_pow,
      Real.sq_sqrt (by norm_num), EuclideanSpace.real_norm_sq_eq]
    have hdot : (u.ofLp - v.ofLp) ⬝ᵥ (u.ofLp - v.ofLp) = ∑ i : Fin 3, (u - v) i ^ 2 := by
      simp [dotProduct, sq]
    simpa [Real.rpow_two, Real.norm_eq_abs, sq_abs, hdot] using
      frobNormSq_exp_crossProductMatrix_mul_sub_le u.ofLp v.ofLp hS
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1 hsq

end FrobeniusAux

/-- Frobenius-norm Lipschitz bound for `(exp(û) - exp(v̂)) * S` when `S ∈ O(3)` (in
`Matrix.Norms.Frobenius` scope): `‖(exp(û) - exp(v̂)) * S‖_F ≤ √3 * ‖u - v‖`. -/
theorem norm_exp_crossProductMatrix_mul_sub_frobenius_le (u v : EuclideanSpace ℝ (Fin 3))
    {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    (open scoped Matrix.Norms.Frobenius in
      ‖(NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)) * S‖) ≤
      Real.sqrt 3 * ‖u - v‖ :=
  norm_exp_crossProductMatrix_mul_sub_frobenius_le_aux u v hS

/-- Frobenius-norm Lipschitz bound for `exp(û) - exp(v̂)` (in `Matrix.Norms.Frobenius` scope):
`‖exp(û) - exp(v̂)‖_F ≤ √3 * ‖u - v‖`. -/
theorem norm_exp_crossProductMatrix_sub_frobenius_le (u v : EuclideanSpace ℝ (Fin 3)) :
    (open scoped Matrix.Norms.Frobenius in
      ‖NormedSpace.exp (TauCeti.crossProductMatrix ℝ u.ofLp) -
        NormedSpace.exp (TauCeti.crossProductMatrix ℝ v.ofLp)‖) ≤
      Real.sqrt 3 * ‖u - v‖ := by
  simpa using norm_exp_crossProductMatrix_mul_sub_frobenius_le u v (S := 1) (one_mem _)

end Matrix

/-! ### 5. Geodesic Exponential Bridge on `S²` -/

namespace Metric

section SphereCrossBridge

open TauCeti

/-- The rotation axis vector `p ⨯₃ dι_p(v) : Fin 3 → ℝ` associated to a tangent vector
`v : TangentSpace (𝓡 2) p` on the unit $2$-sphere `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`.
-/
@[expose] noncomputable def sphereCrossTangent
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) p) : Fin 3 → ℝ :=
  (p : EuclideanSpace ℝ (Fin 3)).ofLp ⨯₃
    (mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      p v).ofLp

/-- Definitional unfolding of `Metric.sphereCrossTangent`. -/
theorem sphereCrossTangent_def
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) p) :
    sphereCrossTangent p v =
      (p : EuclideanSpace ℝ (Fin 3)).ofLp ⨯₃
        (mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          p v).ofLp :=
  (rfl)

/-- At `v = 0`, `Metric.sphereCrossTangent p 0 = 0`. -/
@[simp, grind =]
theorem sphereCrossTangent_zero (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereCrossTangent p 0 = 0 := by
  rw [sphereCrossTangent_def, map_zero]
  exact (crossProduct _).map_zero

/-- Crossing `Metric.sphereCrossTangent p v` with the base point `p` recovers the embedded
tangent vector `dι_p(v)`. -/
theorem cross_sphereCrossTangent
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) p) :
    sphereCrossTangent p v ⨯₃ (p : EuclideanSpace ℝ (Fin 3)).ofLp =
      (mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        p v).ofLp := by
  set w :=
    (mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
      p v).ofLp
  have hp : (p : EuclideanSpace ℝ (Fin 3)).ofLp ⬝ᵥ (p : EuclideanSpace ℝ (Fin 3)).ofLp = 1 := by
    have hnorm := norm_eq_of_mem_sphere p
    have hsq : ‖(p : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by rw [hnorm, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq] at hsq
    simpa [dotProduct, sq] using hsq
  have hpw : (p : EuclideanSpace ℝ (Fin 3)).ofLp ⬝ᵥ w = 0 := by
    have hinner := inner_coe_mvfderiv_subtypeVal_sphere p v
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at hinner
    exact hinner
  rw [sphereCrossTangent_def, cross_cross_eq_smul_sub_smul, hp, one_smul,
    dotProduct_comm w _, hpw, zero_smul, sub_zero]

/-- The ambient image `dι_p(v)` lies in `Metric.sphereTangentSpace p`. -/
theorem mvfderiv_coe_sphere_mem_sphereTangentSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} [Fact (finrank ℝ E = n + 1)]
    (p : sphere (0 : E) 1) (v : TangentSpace (𝓡 n) p) :
    mvfderiv (𝓡 n) ((↑) : sphere (0 : E) 1 → E) p v ∈ sphereTangentSpace p :=
  mem_sphereTangentSpace.2 (inner_coe_mvfderiv_subtypeVal_sphere p v)

/-- `Metric.sphereCrossTangent p v` has `L²` norm equal to the round tangent norm `‖v‖`. -/
theorem norm_sphereCrossTangent
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) p) :
    ‖WithLp.toLp 2 (sphereCrossTangent p v)‖ = ‖v‖ := by
  let dv : EuclideanSpace ℝ (Fin 3) :=
    mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p v
  have hinner : ⟪(p : EuclideanSpace ℝ (Fin 3)), dv⟫ = 0 :=
    inner_coe_mvfderiv_subtypeVal_sphere p v
  have hsq : ‖WithLp.toLp 2 (sphereCrossTangent p v)‖ ^ 2 = ‖v‖ ^ 2 := by
    have heq : WithLp.toLp 2 (sphereCrossTangent p v) =
        WithLp.toLp 2 ((crossProductMatrix ℝ (p : EuclideanSpace ℝ (Fin 3)).ofLp) *ᵥ dv.ofLp) := by
      ext i; simp [sphereCrossTangent_def, dv, crossProductMatrix_mulVec]
    rw [heq, Matrix.norm_sq_crossProductMatrix_mulVec, norm_eq_of_mem_sphere p, one_pow, one_mul,
      hinner, norm_tangentSpace_sphere]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg v)).1 hsq

/-- Geodesic exponential bridge on `S²`: in ambient coordinates, `TauCeti.Manifold.riemannianExp`
at `(p, v)` equals `NormedSpace.exp (crossProductMatrix ℝ (sphereCrossTangent p v)) *ᵥ p`. -/
theorem coe_riemannianExp_sphere_eq_exp_crossProductMatrix
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) p) :
    ((TauCeti.Manifold.riemannianExp (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p v :
        EuclideanSpace ℝ (Fin 3))).ofLp =
      NormedSpace.exp (crossProductMatrix ℝ (sphereCrossTangent p v)) *ᵥ
        (p : EuclideanSpace ℝ (Fin 3)).ofLp := by
  have hnorm : Real.sqrt (sphereCrossTangent p v ⬝ᵥ sphereCrossTangent p v) = ‖v‖ := by
    have hs := norm_sphereCrossTangent p v
    rw [EuclideanSpace.norm_eq] at hs
    simpa [dotProduct, sq] using hs
  have hdot : sphereCrossTangent p v ⬝ᵥ (p : EuclideanSpace ℝ (Fin 3)).ofLp = 0 := by
    rw [sphereCrossTangent_def, dotProduct_comm]
    exact dot_self_cross _ _
  have hsinc_v : Real.sinc ‖v‖ •
      mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p v
      = (Real.sin ‖v‖ / ‖v‖) •
        mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
          p v := by
    by_cases hv : v = 0
    · rw [hv, map_zero, smul_zero, smul_zero]
    · rw [Real.sinc_of_ne_zero (norm_ne_zero_iff.2 hv)]
  rw [coe_riemannianExp_sphere, ← hsinc_v]
  ext i
  rw [Matrix.exp_crossProductMatrix_mulVec, hnorm, cross_sphereCrossTangent, hdot, mul_zero,
    zero_smul, add_zero]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Pi.add_apply, Pi.smul_apply]

/-- Geodesic exponential bridge on `S²` in explicit Rodrigues form. -/
theorem coe_riemannianExp_sphere_eq_rodriguesMatrix
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : TangentSpace (𝓡 2) p) :
    ((TauCeti.Manifold.riemannianExp (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p v :
        EuclideanSpace ℝ (Fin 3))).ofLp =
      Matrix.rodriguesMatrix (sphereCrossTangent p v) *ᵥ
        (p : EuclideanSpace ℝ (Fin 3)).ofLp := by
  rw [coe_riemannianExp_sphere_eq_exp_crossProductMatrix,
    Matrix.exp_crossProductMatrix_eq_rodriguesMatrix]

/-- Global unit-constant Lipschitz bound on `S²` in terms of the cross-tangent axes:
`‖exp_p(v) - exp_q(w)‖ ≤ ‖p - q‖ + ‖sphereCrossTangent p v - sphereCrossTangent q w‖`. -/
theorem norm_riemannianExp_sphere_sub_le_cross
    (p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) p) (w : TangentSpace (𝓡 2) q) :
    ‖(TauCeti.Manifold.riemannianExp (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p v :
          EuclideanSpace ℝ (Fin 3)) -
        (TauCeti.Manifold.riemannianExp (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) q w :
          EuclideanSpace ℝ (Fin 3))‖ ≤
      ‖(p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))‖ +
        ‖WithLp.toLp 2 (sphereCrossTangent p v - sphereCrossTangent q w)‖ := by
  have hl :
      (TauCeti.Manifold.riemannianExp (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p v :
          EuclideanSpace ℝ (Fin 3)) =
        WithLp.toLp 2 (NormedSpace.exp (crossProductMatrix ℝ (sphereCrossTangent p v)) *ᵥ
          (p : EuclideanSpace ℝ (Fin 3)).ofLp) := by
    ext i
    exact congrFun (coe_riemannianExp_sphere_eq_exp_crossProductMatrix p v) i
  have hr :
      (TauCeti.Manifold.riemannianExp (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) q w :
          EuclideanSpace ℝ (Fin 3)) =
        WithLp.toLp 2 (NormedSpace.exp (crossProductMatrix ℝ (sphereCrossTangent q w)) *ᵥ
          (q : EuclideanSpace ℝ (Fin 3)).ofLp) := by
    ext i
    exact congrFun (coe_riemannianExp_sphere_eq_exp_crossProductMatrix q w) i
  rw [hl, hr]
  have hduh := Matrix.norm_exp_crossProductMatrix_mulVec_sub_le
    (WithLp.toLp 2 (sphereCrossTangent p v)) (WithLp.toLp 2 (sphereCrossTangent q w))
    (p : EuclideanSpace ℝ (Fin 3)) (q : EuclideanSpace ℝ (Fin 3))
  have hsub_eq :
      WithLp.toLp 2 (sphereCrossTangent p v) - WithLp.toLp 2 (sphereCrossTangent q w) =
        WithLp.toLp 2 (sphereCrossTangent p v - sphereCrossTangent q w) := rfl
  simpa only [norm_eq_of_mem_sphere q, mul_one, hsub_eq] using hduh

private lemma norm_sphereCrossTangent_sub_le_left
    (p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) p) (w : TangentSpace (𝓡 2) q) :
    ‖WithLp.toLp 2 (sphereCrossTangent p v - sphereCrossTangent q w)‖ ≤
      ‖v‖ * ‖(p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))‖ +
        ‖mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p v -
          mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            q w‖ := by
  let dv := mvfderiv (𝓡 2)
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) p v
  let dw := mvfderiv (𝓡 2)
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) q w
  have hsplit : WithLp.toLp 2 (sphereCrossTangent p v - sphereCrossTangent q w) =
      WithLp.toLp 2 ((crossProductMatrix ℝ ((p : EuclideanSpace ℝ (Fin 3)) -
        (q : EuclideanSpace ℝ (Fin 3))).ofLp) *ᵥ dv.ofLp) +
        WithLp.toLp 2 ((crossProductMatrix ℝ (q : EuclideanSpace ℝ (Fin 3)).ofLp) *ᵥ
          (dv - dw).ofLp) := by
    ext i
    simp only [sphereCrossTangent_def, dv, dw, PiLp.add_apply, crossProductMatrix_mulVec]
    have hcr : (p : EuclideanSpace ℝ (Fin 3)).ofLp ⨯₃ dv.ofLp -
        (q : EuclideanSpace ℝ (Fin 3)).ofLp ⨯₃ dw.ofLp =
        ((p : EuclideanSpace ℝ (Fin 3)).ofLp - (q : EuclideanSpace ℝ (Fin 3)).ofLp) ⨯₃ dv.ofLp +
          (q : EuclideanSpace ℝ (Fin 3)).ofLp ⨯₃ (dv.ofLp - dw.ofLp) := by
      rw [LinearMap.map_sub₂, map_sub]
      abel
    exact congrFun hcr i
  rw [hsplit]
  have ha := Matrix.norm_crossProductMatrix_mulVec_le
    ((p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))) dv
  have hb := Matrix.norm_crossProductMatrix_mulVec_le (q : EuclideanSpace ℝ (Fin 3)) (dv - dw)
  have hdv : ‖dv‖ = ‖v‖ := (norm_tangentSpace_sphere p v).symm
  rw [hdv] at ha
  rw [norm_eq_of_mem_sphere q, one_mul] at hb
  exact (norm_add_le _ _).trans (by linarith [ha, hb])

/-- Joint global Lipschitz bound for `TauCeti.Manifold.riemannianExp` on `S²`:
`‖exp_p(v) - exp_q(w)‖ ≤ (1 + min ‖v‖ ‖w‖) * ‖p - q‖ + ‖dι_p(v) - dι_q(w)‖`. -/
theorem norm_riemannianExp_sphere_sub_le
    (p q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    (v : TangentSpace (𝓡 2) p) (w : TangentSpace (𝓡 2) q) :
    ‖(TauCeti.Manifold.riemannianExp (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p v :
          EuclideanSpace ℝ (Fin 3)) -
        (TauCeti.Manifold.riemannianExp (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) q w :
          EuclideanSpace ℝ (Fin 3))‖ ≤
      (1 + min ‖v‖ ‖w‖) * ‖(p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))‖ +
        ‖mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p v -
          mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            q w‖ := by
  have h1 := norm_sphereCrossTangent_sub_le_left p q v w
  have h2 : ‖WithLp.toLp 2 (sphereCrossTangent p v - sphereCrossTangent q w)‖ ≤
      ‖w‖ * ‖(p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))‖ +
        ‖mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p v -
          mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            q w‖ := by
    have hsym := norm_sphereCrossTangent_sub_le_left q p w v
    have hneg : ‖WithLp.toLp 2 (sphereCrossTangent q w - sphereCrossTangent p v)‖ =
        ‖WithLp.toLp 2 (sphereCrossTangent p v - sphereCrossTangent q w)‖ := by
      rw [← norm_neg]
      congr 1
      ext i
      simp
    rwa [hneg, norm_sub_rev (q : EuclideanSpace ℝ (Fin 3)),
      norm_sub_rev (mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) q w)] at hsym
  have hmin : ‖WithLp.toLp 2 (sphereCrossTangent p v - sphereCrossTangent q w)‖ ≤
      min ‖v‖ ‖w‖ * ‖(p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))‖ +
        ‖mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            p v -
          mvfderiv (𝓡 2) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
            q w‖ := by
    rcases le_total ‖v‖ ‖w‖ with hvw | hwv
    · rwa [min_eq_left hvw]
    · rwa [min_eq_right hwv]
  have hbase := norm_riemannianExp_sphere_sub_le_cross p q v w
  linarith

/-- Fixed-base-point unit-constant global Lipschitz bound for `TauCeti.Manifold.riemannianExp`
on `S²`: `‖exp_p(v) - exp_p(w)‖ ≤ ‖v - w‖`. -/
theorem norm_riemannianExp_sphere_same_base_sub_le
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v w : TangentSpace (𝓡 2) p) :
    ‖(TauCeti.Manifold.riemannianExp (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p v :
          EuclideanSpace ℝ (Fin 3)) -
        (TauCeti.Manifold.riemannianExp (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p w :
          EuclideanSpace ℝ (Fin 3))‖ ≤
      ‖v - w‖ := by
  have h := norm_riemannianExp_sphere_sub_le p p v w
  rw [sub_self, norm_zero, mul_zero, zero_add, ← map_sub, ← norm_tangentSpace_sphere] at h
  exact h

end SphereCrossBridge

end Metric

/-! ### 6. Two-Dimensional `SO(2)` Rotation Matrices and `S¹` Exponential Bridge -/

namespace Matrix

/-- Planar counter-clockwise rotation matrix `rotMatrix2D θ ∈ SO(2)` by angle `θ : ℝ`. -/
@[expose] noncomputable def rotMatrix2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Definitional unfolding of `Matrix.rotMatrix2D`. -/
theorem rotMatrix2D_def (θ : ℝ) :
    rotMatrix2D θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] :=
  (rfl)

@[simp, grind =] theorem rotMatrix2D_zero_zero (θ : ℝ) : rotMatrix2D θ 0 0 = Real.cos θ := (rfl)

@[simp, grind =] theorem rotMatrix2D_zero_one (θ : ℝ) : rotMatrix2D θ 0 1 = -Real.sin θ := (rfl)

@[simp, grind =] theorem rotMatrix2D_one_zero (θ : ℝ) : rotMatrix2D θ 1 0 = Real.sin θ := (rfl)

@[simp, grind =] theorem rotMatrix2D_one_one (θ : ℝ) : rotMatrix2D θ 1 1 = Real.cos θ := (rfl)

/-- `TauCeti.JFin 1 ℝ` belongs to `LieAlgebra.Orthogonal.so (Fin 2) ℝ`. -/
theorem JFin_one_mem_so : TauCeti.JFin 1 ℝ ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ :=
  (LieAlgebra.Orthogonal.mem_so (Fin 2) ℝ (TauCeti.JFin 1 ℝ)).mpr (TauCeti.JFin_transpose 1 ℝ)

/-- At angle `0`, `Matrix.rotMatrix2D 0 = 1`. -/
@[simp, grind =]
theorem rotMatrix2D_zero : rotMatrix2D 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Angle-addition law `rotMatrix2D (θ₁ + θ₂) = rotMatrix2D θ₁ * rotMatrix2D θ₂`. -/
theorem rotMatrix2D_add (θ₁ θ₂ : ℝ) :
    rotMatrix2D (θ₁ + θ₂) = rotMatrix2D θ₁ * rotMatrix2D θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Negating the rotation angle transposes `Matrix.rotMatrix2D θ`. -/
@[simp, grind =]
theorem rotMatrix2D_neg (θ : ℝ) : rotMatrix2D (-θ) = (rotMatrix2D θ)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Every planar rotation `Matrix.rotMatrix2D θ` belongs to
`Matrix.specialOrthogonalGroup (Fin 2) ℝ`. -/
theorem rotMatrix2D_mem_specialOrthogonalGroup (θ : ℝ) :
    rotMatrix2D θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff]
  simp only [rotMatrix2D_zero_zero, rotMatrix2D_one_one, rotMatrix2D_zero_one,
    rotMatrix2D_one_zero, true_and]
  rw [neg_sq, add_comm]
  exact Real.sin_sq_add_cos_sq θ

/-- `Matrix.rotMatrix2D θ` preserves the Euclidean `L²` norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_rotMatrix2D_mulVec (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 (rotMatrix2D θ *ᵥ v.ofLp)‖ = ‖v‖ :=
  norm_toLp_of_dotProduct_eq _ v
    (dotProduct_mulVec_of_mem_orthogonalGroup (rotMatrix2D_mem_specialOrthogonalGroup θ).1
      v.ofLp v.ofLp)

section ExpSO2Aux

open scoped Matrix.Norms.Operator

private lemma exp_so2_eq_rotMatrix2D_aux (θ : ℝ) :
    NormedSpace.exp (θ • TauCeti.JFin 1 ℝ) = rotMatrix2D θ := by
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ rotMatrix2D (t * θ)
  let f' : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ Matrix.of ![![-θ * Real.sin (t * θ), -θ * Real.cos (t * θ)],
      ![θ * Real.cos (t * θ), -θ * Real.sin (t * θ)]]
  have hf : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    refine hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ ?_
    have ht : HasDerivAt (fun s : ℝ ↦ s * θ) θ t := by
      simpa using (hasDerivAt_id t).mul_const θ
    fin_cases i <;> fin_cases j
    · exact (ht.cos).congr_deriv (by simp [f']; ring)
    · exact (ht.sin.fun_neg).congr_deriv (by simp [f']; ring)
    · exact (ht.sin).congr_deriv (by simp [f']; ring)
    · exact (ht.cos).congr_deriv (by simp [f']; ring)
  have hode : ∀ t : ℝ, f' t = (θ • TauCeti.JFin 1 ℝ) * f t := fun t ↦ by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, f', TauCeti.JFin_one_eq, Matrix.mul_apply, Fin.sum_univ_two]
  calc
    NormedSpace.exp (θ • TauCeti.JFin 1 ℝ) = f 1 :=
      exp_matrix_eq_of_ode (θ • TauCeti.JFin 1 ℝ) f f' (by simp [f]) hf hode
    _ = rotMatrix2D θ := by simp [f]

end ExpSO2Aux

/-- Planar matrix exponential identity on `so(2)`:
`NormedSpace.exp (θ • TauCeti.JFin 1 ℝ) = rotMatrix2D θ`. -/
theorem exp_so2_eq_rotMatrix2D (θ : ℝ) :
    NormedSpace.exp (θ • TauCeti.JFin 1 ℝ) = rotMatrix2D θ :=
  exp_so2_eq_rotMatrix2D_aux θ

/-- Every matrix exponential of `A ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ` equals
`rotMatrix2D (A 1 0)`. -/
theorem exp_mem_so_fin_two_eq_rotMatrix2D {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hA : A ∈ LieAlgebra.Orthogonal.so (Fin 2) ℝ) :
    NormedSpace.exp A = rotMatrix2D (A 1 0) := by
  have hT : ∀ i j, A j i = -A i j := fun i j ↦
    congrFun (congrFun ((LieAlgebra.Orthogonal.mem_so (Fin 2) ℝ A).mp hA) i) j
  have h00 : A 0 0 = 0 := by linarith [hT 0 0]
  have h11 : A 1 1 = 0 := by linarith [hT 1 1]
  have h01 : A 0 1 = -A 1 0 := hT 1 0
  have hAeq : A = A 1 0 • TauCeti.JFin 1 ℝ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [TauCeti.JFin_one_eq, h00, h11, h01]
  conv_lhs => rw [hAeq]
  exact exp_so2_eq_rotMatrix2D (A 1 0)

/-- Global unit-constant Lipschitz bound for `Matrix.rotMatrix2D` on `EuclideanSpace ℝ (Fin 2)`:
`‖rotMatrix2D θ₁ *ᵥ x - rotMatrix2D θ₂ *ᵥ y‖ ≤ ‖x - y‖ + |θ₁ - θ₂| * ‖y‖`. -/
theorem norm_rotMatrix2D_mulVec_sub_le (θ₁ θ₂ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    ‖WithLp.toLp 2 (rotMatrix2D θ₁ *ᵥ x.ofLp) - WithLp.toLp 2 (rotMatrix2D θ₂ *ᵥ y.ofLp)‖ ≤
      ‖x - y‖ + |θ₁ - θ₂| * ‖y‖ := by
  have hadd : rotMatrix2D θ₂ * (rotMatrix2D (θ₁ - θ₂) - 1) = rotMatrix2D θ₁ - rotMatrix2D θ₂ := by
    rw [Matrix.mul_sub, Matrix.mul_one, ← rotMatrix2D_add, add_sub_cancel]
  have hsplit :
      WithLp.toLp 2 (rotMatrix2D θ₁ *ᵥ x.ofLp) - WithLp.toLp 2 (rotMatrix2D θ₂ *ᵥ y.ofLp) =
        WithLp.toLp 2 (rotMatrix2D θ₁ *ᵥ (x - y).ofLp) +
          WithLp.toLp 2 (rotMatrix2D θ₂ *ᵥ ((rotMatrix2D (θ₁ - θ₂) - 1) *ᵥ y.ofLp)) := by
    ext i
    simp only [PiLp.sub_apply, PiLp.add_apply]
    rw [Matrix.mulVec_mulVec, hadd, Matrix.sub_mulVec, show (x - y).ofLp = x.ofLp - y.ofLp from rfl,
      Matrix.mulVec_sub]
    simp only [Pi.sub_apply]
    ring
  rw [hsplit]
  have h1 := norm_add_le
    (WithLp.toLp 2 (rotMatrix2D θ₁ *ᵥ (x - y).ofLp))
    (WithLp.toLp 2 (rotMatrix2D θ₂ *ᵥ ((rotMatrix2D (θ₁ - θ₂) - 1) *ᵥ y.ofLp)))
  rw [norm_rotMatrix2D_mulVec θ₁ (x - y),
    norm_rotMatrix2D_mulVec θ₂ (WithLp.toLp 2 ((rotMatrix2D (θ₁ - θ₂) - 1) *ᵥ y.ofLp))] at h1
  have hsq :
      ‖WithLp.toLp 2 ((rotMatrix2D (θ₁ - θ₂) - 1) *ᵥ y.ofLp)‖ ^ 2 ≤ (|θ₁ - θ₂| * ‖y‖) ^ 2 := by
    rw [mul_pow, sq_abs, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Matrix.sub_mulVec, Matrix.one_mulVec]
    simp only [Fin.sum_univ_two, Pi.sub_apply, Matrix.mulVec, dotProduct,
      rotMatrix2D_zero_zero, rotMatrix2D_zero_one, rotMatrix2D_one_zero, rotMatrix2D_one_one]
    have hexp :
        ((Real.cos (θ₁ - θ₂) * y.ofLp 0 + -(Real.sin (θ₁ - θ₂) * y.ofLp 1) - y.ofLp 0) ^ 2 +
            (Real.sin (θ₁ - θ₂) * y.ofLp 0 + Real.cos (θ₁ - θ₂) * y.ofLp 1 - y.ofLp 1) ^ 2) =
          (4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2) * (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) := by
      have hcos2 := Real.cos_two_mul' ((θ₁ - θ₂) / 2)
      rw [show 2 * ((θ₁ - θ₂) / 2) = θ₁ - θ₂ by ring] at hcos2
      have hid := Real.sin_sq_add_cos_sq (θ₁ - θ₂)
      have hhalf := Real.sin_sq_add_cos_sq ((θ₁ - θ₂) / 2)
      linear_combination (y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2) * (hid - 2 * hcos2 - 2 * hhalf)
    have hsin : 4 * Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ (θ₁ - θ₂) ^ 2 := by
      have hsin1 : Real.sin ((θ₁ - θ₂) / 2) ^ 2 ≤ ((θ₁ - θ₂) / 2) ^ 2 := by
        simpa [sq_abs] using sq_le_sq' (neg_le_of_abs_le Real.abs_sin_le_abs)
          (le_of_abs_le Real.abs_sin_le_abs)
      linarith
    have hy_nonneg : 0 ≤ y.ofLp 0 ^ 2 + y.ofLp 1 ^ 2 := by positivity
    simpa [hexp] using mul_le_mul_of_nonneg_right hsin hy_nonneg
  have hle := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg y))).1 hsq
  linarith

end Matrix

namespace Metric

section CircleExpBridge

open TauCeti

/-- Signed rotation angle `(TauCeti.JFin 1 ℝ *ᵥ p) ⬝ᵥ dι_p(v)` associated to a tangent vector
`v : TangentSpace (𝓡 1) p` on the unit circle `S¹`. -/
@[expose] noncomputable def sphereSignedAngle2D
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : TangentSpace (𝓡 1) p) : ℝ :=
  (TauCeti.JFin 1 ℝ *ᵥ (p : EuclideanSpace ℝ (Fin 2)).ofLp) ⬝ᵥ
    (mvfderiv (𝓡 1) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
      p v).ofLp

/-- Definitional unfolding of `Metric.sphereSignedAngle2D`. -/
theorem sphereSignedAngle2D_def
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : TangentSpace (𝓡 1) p) :
    sphereSignedAngle2D p v =
      (TauCeti.JFin 1 ℝ *ᵥ (p : EuclideanSpace ℝ (Fin 2)).ofLp) ⬝ᵥ
        (mvfderiv (𝓡 1) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
          p v).ofLp :=
  (rfl)

private lemma circle_sphere_coords (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : TangentSpace (𝓡 1) p) :
    (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 ^ 2 + (p : EuclideanSpace ℝ (Fin 2)).ofLp 1 ^ 2 = 1 ∧
      (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 *
          (mvfderiv (𝓡 1) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
            p v).ofLp 0 +
        (p : EuclideanSpace ℝ (Fin 2)).ofLp 1 *
          (mvfderiv (𝓡 1) ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2))
            p v).ofLp 1 = 0 := by
  refine ⟨?_, ?_⟩
  · have h := norm_eq_of_mem_sphere p
    have hsq : ‖(p : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by rw [h, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at hsq
    exact hsq
  · have hinner := inner_coe_mvfderiv_subtypeVal_sphere p v
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    simpa [dotProduct, Fin.sum_univ_two, mul_comm] using hinner

/-- The absolute value of `Metric.sphereSignedAngle2D p v` equals the round tangent norm `‖v‖`. -/
theorem abs_sphereSignedAngle2D_eq_norm
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : TangentSpace (𝓡 1) p) :
    |sphereSignedAngle2D p v| = ‖v‖ := by
  obtain ⟨hp, hpw⟩ := circle_sphere_coords p v
  let dv := mvfderiv (𝓡 1)
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) p v
  have hsq_eq : sphereSignedAngle2D p v ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_tangentSpace_sphere, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
      sphereSignedAngle2D_def, TauCeti.JFin_one_eq]
    simp only [Nat.reduceAdd, Matrix.cons_mulVec, Matrix.cons_dotProduct, zero_mul, neg_mul,
      one_mul, Matrix.dotProduct_of_isEmpty, add_zero, zero_add, Matrix.empty_mulVec, Fin.isValue]
    change (-((p : EuclideanSpace ℝ (Fin 2)).ofLp 1 * dv.ofLp 0) +
        (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 * dv.ofLp 1) ^ 2 =
      dv.ofLp 0 ^ 2 + dv.ofLp 1 ^ 2
    linear_combination (dv.ofLp 0 ^ 2 + dv.ofLp 1 ^ 2) * hp -
      ((p : EuclideanSpace ℝ (Fin 2)).ofLp 0 * dv.ofLp 0 +
        (p : EuclideanSpace ℝ (Fin 2)).ofLp 1 * dv.ofLp 1) * hpw
  rw [← sq_eq_sq₀ (abs_nonneg _) (norm_nonneg v), sq_abs, hsq_eq]

/-- Geodesic exponential bridge on `S¹`: `TauCeti.Manifold.riemannianExp` at `(p, v)` equals
`Matrix.rotMatrix2D (sphereSignedAngle2D p v) *ᵥ p`. -/
theorem coe_riemannianExp_circle_eq_rotMatrix2D
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : TangentSpace (𝓡 1) p) :
    ((TauCeti.Manifold.riemannianExp (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) p v :
        EuclideanSpace ℝ (Fin 2))).ofLp =
      Matrix.rotMatrix2D (sphereSignedAngle2D p v) *ᵥ
        (p : EuclideanSpace ℝ (Fin 2)).ofLp := by
  obtain ⟨hp, hpw⟩ := circle_sphere_coords p v
  let dv := mvfderiv (𝓡 1)
    ((↑) : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)) p v
  set α := sphereSignedAngle2D p v
  have hdv : dv.ofLp = α • (TauCeti.JFin 1 ℝ *ᵥ (p : EuclideanSpace ℝ (Fin 2)).ofLp) := by
    have hα : α = -((p : EuclideanSpace ℝ (Fin 2)).ofLp 1) * dv.ofLp 0 +
        (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 * dv.ofLp 1 := by
      simp [α, sphereSignedAngle2D_def, TauCeti.JFin_one_eq, dotProduct, Fin.sum_univ_two,
        Matrix.mulVec, dv]
    ext i
    fin_cases i <;> simp [TauCeti.JFin_one_eq, dotProduct, Fin.sum_univ_two, hα]
    · linear_combination -dv.ofLp 0 * hp + (p : EuclideanSpace ℝ (Fin 2)).ofLp 0 * hpw
    · linear_combination -dv.ofLp 1 * hp + (p : EuclideanSpace ℝ (Fin 2)).ofLp 1 * hpw
  have hnorm_v : ‖v‖ = |α| := (abs_sphereSignedAngle2D_eq_norm p v).symm
  have hcos : Real.cos ‖v‖ = Real.cos α := by rw [hnorm_v, Real.cos_abs]
  have hsinc_mul : (Real.sin ‖v‖ / ‖v‖) * α = Real.sin α := by
    by_cases hα0 : α = 0
    · simp [hα0]
    · have hpos : 0 < |α| := abs_pos.2 hα0
      have hsinc_abs : Real.sinc |α| = Real.sinc α := by
        rcases abs_cases α with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
      have hs : Real.sin ‖v‖ / ‖v‖ = Real.sinc α := by
        rw [hnorm_v, ← Real.sinc_of_ne_zero hpos.ne', hsinc_abs]
      rw [hs, mul_comm, Real.mul_sinc]
  rw [coe_riemannianExp_sphere]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change Real.cos ‖v‖ * (p : EuclideanSpace ℝ (Fin 2)).ofLp i +
      (Real.sin ‖v‖ / ‖v‖) * dv.ofLp i =
    (Matrix.rotMatrix2D α *ᵥ (p : EuclideanSpace ℝ (Fin 2)).ofLp) i
  rw [hdv, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hsinc_mul, hcos]
  fin_cases i <;>
    simp [TauCeti.JFin_one_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Exponential form of the geodesic bridge on `S¹`: `TauCeti.Manifold.riemannianExp` equals
`NormedSpace.exp (sphereSignedAngle2D p v • TauCeti.JFin 1 ℝ) *ᵥ p`. -/
theorem coe_riemannianExp_circle_eq_exp_so2
    (p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (v : TangentSpace (𝓡 1) p) :
    ((TauCeti.Manifold.riemannianExp (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) p v :
        EuclideanSpace ℝ (Fin 2))).ofLp =
      NormedSpace.exp (sphereSignedAngle2D p v • TauCeti.JFin 1 ℝ) *ᵥ
        (p : EuclideanSpace ℝ (Fin 2)).ofLp := by
  rw [coe_riemannianExp_circle_eq_rotMatrix2D, Matrix.exp_so2_eq_rotMatrix2D]

/-- Joint global unit-constant Lipschitz bound for `TauCeti.Manifold.riemannianExp` on `S¹`:
`‖exp_p(v) - exp_q(w)‖ ≤ ‖p - q‖ + |sphereSignedAngle2D p v - sphereSignedAngle2D q w|`. -/
theorem norm_riemannianExp_circle_sub_le
    (p q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (v : TangentSpace (𝓡 1) p) (w : TangentSpace (𝓡 1) q) :
    ‖(TauCeti.Manifold.riemannianExp (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) p v :
          EuclideanSpace ℝ (Fin 2)) -
        (TauCeti.Manifold.riemannianExp (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) q w :
          EuclideanSpace ℝ (Fin 2))‖ ≤
      ‖(p : EuclideanSpace ℝ (Fin 2)) - (q : EuclideanSpace ℝ (Fin 2))‖ +
        |sphereSignedAngle2D p v - sphereSignedAngle2D q w| := by
  have hl :
      (TauCeti.Manifold.riemannianExp (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) p v :
          EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 (Matrix.rotMatrix2D (sphereSignedAngle2D p v) *ᵥ
          (p : EuclideanSpace ℝ (Fin 2)).ofLp) := by
    ext i; exact congrFun (coe_riemannianExp_circle_eq_rotMatrix2D p v) i
  have hr :
      (TauCeti.Manifold.riemannianExp (𝓡 1) (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) q w :
          EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 (Matrix.rotMatrix2D (sphereSignedAngle2D q w) *ᵥ
          (q : EuclideanSpace ℝ (Fin 2)).ofLp) := by
    ext i; exact congrFun (coe_riemannianExp_circle_eq_rotMatrix2D q w) i
  rw [hl, hr]
  simpa only [norm_eq_of_mem_sphere q, mul_one] using
    Matrix.norm_rotMatrix2D_mulVec_sub_le (sphereSignedAngle2D p v) (sphereSignedAngle2D q w)
      (p : EuclideanSpace ℝ (Fin 2)) (q : EuclideanSpace ℝ (Fin 2))

end CircleExpBridge

end Metric

/-! ### 7. Explicit Rotation and Non-Commutativity Witnesses -/

namespace Matrix

/-- Explicit $\pi/2$ Rodrigues rotation witness: rotating $e_0 = (1, 0, 0)$ by $(\pi/2) e_2$
yields $e_1 = (0, 1, 0)$. -/
theorem rodriguesMatrix_pi_div_two_e2_mulVec_e0 :
    rodriguesMatrix ![0, 0, Real.pi / 2] *ᵥ ![1, 0, 0] = ![0, 1, 0] := by
  have hdot : (![0, 0, Real.pi / 2] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, Real.pi / 2] = (Real.pi / 2) ^ 2 := by
    simp [dotProduct, Fin.sum_univ_three, sq]
  have hθ : Real.sqrt ((![0, 0, Real.pi / 2] : Fin 3 → ℝ) ⬝ᵥ ![0, 0, Real.pi / 2]) =
      Real.pi / 2 := by
    rw [hdot, Real.sqrt_sq (by positivity)]
  have hsinc : Real.sinc (Real.pi / 2) = 2 / Real.pi := by
    rw [Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_two]
    field_simp
  rw [rodriguesMatrix_mulVec, hθ, Real.cos_pi_div_two, zero_smul, zero_add, hsinc]
  ext i
  fin_cases i <;> simp [cross_apply, dotProduct, Fin.sum_univ_three]

/-- Explicit $\pi/2$ matrix exponential witness:
`exp (crossProductMatrix ℝ ![0, 0, π / 2]) *ᵥ e₀ = e₁`. -/
theorem exp_crossProductMatrix_pi_div_two_e2_mulVec_e0 :
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ ![0, 0, Real.pi / 2]) *ᵥ ![1, 0, 0] =
      ![0, 1, 0] := by
  rw [exp_crossProductMatrix_eq_rodriguesMatrix, rodriguesMatrix_pi_div_two_e2_mulVec_e0]

/-- Explicit $\pi/2$ planar rotation witness: `rotMatrix2D (π / 2) *ᵥ ![1, 0] = ![0, 1]`. -/
theorem rotMatrix2D_pi_div_two_mulVec_e0 :
    rotMatrix2D (Real.pi / 2) *ᵥ ![1, 0] = ![0, 1] := by
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Non-commutativity witness on `so(3)`: `exp(ê₀) * exp(ê₁) ≠ exp(ê₀ + ê₁)`. -/
theorem exp_crossProductMatrix_add_ne_mul :
    NormedSpace.exp (TauCeti.crossProductMatrix ℝ (Pi.single 0 1)) *
        NormedSpace.exp (TauCeti.crossProductMatrix ℝ (Pi.single 1 1)) ≠
      NormedSpace.exp (TauCeti.crossProductMatrix ℝ (Pi.single 0 1) +
        TauCeti.crossProductMatrix ℝ (Pi.single 1 1)) := by
  intro heq
  let e0 : Fin 3 → ℝ := Pi.single 0 1
  let e1 : Fin 3 → ℝ := Pi.single 1 1
  have hmul := congrFun (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M *ᵥ e1) heq) 0
  have hlhs : ((NormedSpace.exp (TauCeti.crossProductMatrix ℝ e0) *
      NormedSpace.exp (TauCeti.crossProductMatrix ℝ e1)) *ᵥ e1) 0 = 0 := by
    have hfix : NormedSpace.exp (TauCeti.crossProductMatrix ℝ e1) *ᵥ e1 = e1 := by
      rw [exp_crossProductMatrix_eq_rodriguesMatrix, rodriguesMatrix_mulVec_self]
    rw [← Matrix.mulVec_mulVec, hfix, exp_crossProductMatrix_mulVec]
    have hdot00 : e0 ⬝ᵥ e0 = 1 := by simp [e0, dotProduct, Fin.sum_univ_three]
    have hdot01 : e0 ⬝ᵥ e1 = 0 := by simp [e0, e1, dotProduct, Fin.sum_univ_three]
    have hcross : (e0 ⨯₃ e1) 0 = 0 := by simp [e0, e1, cross_apply]
    simp [hdot00, hdot01, e1, hcross]
  have hrhs : (NormedSpace.exp (TauCeti.crossProductMatrix ℝ e0 +
      TauCeti.crossProductMatrix ℝ e1) *ᵥ e1) 0 =
      (1 / 2 : ℝ) * Real.sinc (Real.sqrt 2 / 2) ^ 2 := by
    rw [← map_add, exp_crossProductMatrix_mulVec]
    have hdot : (e0 + e1) ⬝ᵥ (e0 + e1) = 2 := by
      simp [e0, e1, dotProduct, Fin.sum_univ_three]; norm_num
    have hdot1 : (e0 + e1) ⬝ᵥ e1 = 1 := by simp [e0, e1, dotProduct, Fin.sum_univ_three]
    have hcross : ((e0 + e1) ⨯₃ e1) 0 = 0 := by simp [e0, e1, cross_apply]
    have he10 : e1 0 = 0 := by simp [e1]
    have hsum0 : (e0 + e1) 0 = 1 := by simp [e0, e1]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hdot, hdot1, hcross, he10, hsum0,
      mul_zero, zero_add, add_zero, mul_one]
  have hpos : 0 < (1 / 2 : ℝ) * Real.sinc (Real.sqrt 2 / 2) ^ 2 := by
    have hpi : 2 < Real.pi := by
      have hlt := Real.sin_lt Real.pi_div_two_pos
      rw [Real.sin_pi_div_two] at hlt
      linarith
    have hlt : Real.sqrt 2 / 2 < Real.pi := by
      have hsq : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by positivity)).2 (by norm_num)
      linarith
    have hsinc : 0 < Real.sinc (Real.sqrt 2 / 2) :=
      Real.sinc_pos (by rw [abs_of_nonneg (by positivity)]; exact hlt)
    positivity
  rw [hlhs, hrhs] at hmul
  exact hpos.ne' hmul.symm

end Matrix
