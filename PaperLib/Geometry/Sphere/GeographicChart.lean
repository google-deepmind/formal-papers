module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Geographic Coordinates and Surface Calculus on the 2-Sphere

This module develops the geographic latitude-longitude chart on the `2`-sphere of radius `a`
in `ℝ³`, parametrized by latitude `θ` and longitude `φ`, together with its right-handed
orthonormal frame `(e_φ, e_θ, n)`, metric tensor, spherical surface differential operators, and
surface divergence and integration-by-parts theorems. All results are proved under standard Lean
axioms.

## Main declarations

* `Geometry.Sphere.unitNormal`, `Geometry.Sphere.spherePoint`, `Geometry.Sphere.coordBasisTheta`,
  `Geometry.Sphere.coordBasisPhi`, `Geometry.Sphere.unitTangentTheta`,
  `Geometry.Sphere.unitTangentPhi`: geographic chart, coordinate basis, and orthonormal triad.
* `Geometry.Sphere.metricTensor`, `Geometry.Sphere.invMetricTensor`,
  `Geometry.Sphere.gramMatrix_coordBasis_eq_metricTensor`,
  `Geometry.Sphere.metricTensor_mul_invMetricTensor`, `Geometry.Sphere.det_metricTensor`: first
  fundamental form `diag(a², a² cos² θ)`, its inverse away from the poles, and determinant.
* `Geometry.Sphere.IsTangential`, `Geometry.Sphere.eq_triad_expansion`,
  `Geometry.Sphere.eq_tangential_expansion`, `Geometry.Sphere.unitNormal_cross_unitNormal_cross`:
  tangentiality predicate with witnesses, triad expansion, and `90°` spherical rotation.
* `Geometry.Sphere.sphericalGrad`, `Geometry.Sphere.sphericalSkewGrad`,
  `Geometry.Sphere.sphericalDiv`, `Geometry.Sphere.normalVorticity`: surface operators, Leibniz
  rules, `sphericalDiv_sphericalSkewGrad_eq_zero`, and `normalVorticity_sphericalGrad_eq_zero`.
* `Geometry.Sphere.sphericalSurfaceIntegral`, `Geometry.Sphere.sphericalSurfaceIntegral_const`,
  `Geometry.Sphere.sphericalSurfaceIntegral_sphericalDiv_eq_zero`,
  `Geometry.Sphere.sphericalSurfaceIntegral_grad_dot_eq_neg`: spherical surface integral, area
  `4πa²`, spherical divergence theorem, and spherical integration by parts.

## References

* Kendall E. Atkinson and Weimin Han, *Spherical Harmonics and Approximations on the Unit Sphere:
  An Introduction*, Lecture Notes in Mathematics, Springer, Heidelberg, 2012.
  DOI: `10.1007/978-3-642-25983-8`.
* Thomas F. Banchoff and Stephen Lovett, *Differential Geometry of Curves and Surfaces*, CRC Press,
  2016. DOI: `10.1201/b18913`.
* John M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, Cham, 2018. DOI: `10.1007/978-3-319-91755-9`, ISBN: `978-3-319-91754-2`.
-/

public section

open scoped Matrix

namespace Geometry.Sphere

/-! ### Geographic Latitude-Longitude Parameterization and Orthonormal Frame -/

/-- Outward unit normal vector on the unit `2`-sphere at latitude `θ` and longitude `φ`. -/
@[expose] noncomputable def unitNormal (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, Real.sin θ]

theorem unitNormal_def (θ φ : ℝ) :
    unitNormal θ φ = ![Real.cos θ * Real.cos φ, Real.cos θ * Real.sin φ, Real.sin θ] := rfl

/-- Point on the sphere of radius `a` at latitude `θ` and longitude `φ`. -/
@[expose] noncomputable def spherePoint (a θ φ : ℝ) : Fin 3 → ℝ := a • unitNormal θ φ

theorem spherePoint_def (a θ φ : ℝ) : spherePoint a θ φ = a • unitNormal θ φ := rfl

/-- Latitude coordinate basis vector `∂_θ spherePoint a θ φ` on the sphere of radius `a`. -/
@[expose] noncomputable def coordBasisTheta (a θ φ : ℝ) : Fin 3 → ℝ :=
  ![-(a * Real.sin θ * Real.cos φ), -(a * Real.sin θ * Real.sin φ), a * Real.cos θ]

theorem coordBasisTheta_def (a θ φ : ℝ) :
    coordBasisTheta a θ φ =
      ![-(a * Real.sin θ * Real.cos φ), -(a * Real.sin θ * Real.sin φ), a * Real.cos θ] := rfl

/-- Longitude coordinate basis vector `∂_φ spherePoint a θ φ` on the sphere of radius `a`. -/
@[expose] noncomputable def coordBasisPhi (a θ φ : ℝ) : Fin 3 → ℝ :=
  ![-(a * Real.cos θ * Real.sin φ), a * Real.cos θ * Real.cos φ, 0]

theorem coordBasisPhi_def (a θ φ : ℝ) :
    coordBasisPhi a θ φ =
      ![-(a * Real.cos θ * Real.sin φ), a * Real.cos θ * Real.cos φ, 0] := rfl

/-- Northward unit tangent vector `e_θ` at latitude `θ` and longitude `φ`. -/
@[expose] noncomputable def unitTangentTheta (θ φ : ℝ) : Fin 3 → ℝ :=
  ![-(Real.sin θ * Real.cos φ), -(Real.sin θ * Real.sin φ), Real.cos θ]

theorem unitTangentTheta_def (θ φ : ℝ) :
    unitTangentTheta θ φ =
      ![-(Real.sin θ * Real.cos φ), -(Real.sin θ * Real.sin φ), Real.cos θ] := rfl

/-- Eastward unit tangent vector `e_φ` at longitude `φ`. -/
@[expose] noncomputable def unitTangentPhi (φ : ℝ) : Fin 3 → ℝ :=
  ![-(Real.sin φ), Real.cos φ, 0]

theorem unitTangentPhi_def (φ : ℝ) : unitTangentPhi φ = ![-(Real.sin φ), Real.cos φ, 0] := rfl

@[simp, grind =] theorem coordBasisTheta_eq_smul (a θ φ : ℝ) :
    coordBasisTheta a θ φ = a • unitTangentTheta θ φ := by
  ext i; fin_cases i <;> simp [coordBasisTheta, unitTangentTheta, mul_assoc]

@[simp, grind =] theorem coordBasisPhi_eq_smul (a θ φ : ℝ) :
    coordBasisPhi a θ φ = (a * Real.cos θ) • unitTangentPhi φ := by
  ext i; fin_cases i <;> simp [coordBasisPhi, unitTangentPhi, mul_assoc]

/-- The outward unit normal has squared Euclidean length `1`. -/
@[simp, grind =] theorem unitNormal_dot_self (θ φ : ℝ) :
    unitNormal θ φ ⬝ᵥ unitNormal θ φ = 1 := by
  rw [unitNormal_def, Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]
  linear_combination (Real.cos θ) ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

/-- Every point `spherePoint a θ φ` has squared Euclidean norm `a ^ 2`. -/
@[simp, grind =] theorem spherePoint_dot_self (a θ φ : ℝ) :
    spherePoint a θ φ ⬝ᵥ spherePoint a θ φ = a ^ 2 := by
  rw [spherePoint_def, smul_dotProduct, dotProduct_smul, unitNormal_dot_self]; simp [sq]

/-- The latitude partial derivative of `spherePoint a θ φ` is `coordBasisTheta a θ φ`. -/
theorem hasDerivAt_spherePoint_theta (a θ φ : ℝ) :
    HasDerivAt (fun θ' ↦ spherePoint a θ' φ) (coordBasisTheta a θ φ) θ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [spherePoint, unitNormal, coordBasisTheta, mul_assoc] using
      (((Real.hasDerivAt_cos θ).mul_const (Real.cos φ)).const_mul a)
  · simpa [spherePoint, unitNormal, coordBasisTheta, mul_assoc] using
      (((Real.hasDerivAt_cos θ).mul_const (Real.sin φ)).const_mul a)
  · simpa [spherePoint, unitNormal, coordBasisTheta] using ((Real.hasDerivAt_sin θ).const_mul a)

/-- The longitude partial derivative of `spherePoint a θ φ` is `coordBasisPhi a θ φ`. -/
theorem hasDerivAt_spherePoint_phi (a θ φ : ℝ) :
    HasDerivAt (fun φ' ↦ spherePoint a θ φ') (coordBasisPhi a θ φ) φ := by
  rw [hasDerivAt_pi]; intro i; fin_cases i
  · simpa [spherePoint, unitNormal, coordBasisPhi, mul_assoc] using
      (((Real.hasDerivAt_cos φ).const_mul (Real.cos θ)).const_mul a)
  · simpa [spherePoint, unitNormal, coordBasisPhi, mul_assoc] using
      (((Real.hasDerivAt_sin φ).const_mul (Real.cos θ)).const_mul a)
  · simpa [spherePoint, unitNormal, coordBasisPhi] using hasDerivAt_const φ (a * Real.sin θ)

@[simp, grind =] theorem unitTangentTheta_dot_self (θ φ : ℝ) :
    unitTangentTheta θ φ ⬝ᵥ unitTangentTheta θ φ = 1 := by
  rw [unitTangentTheta_def, Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]
  linear_combination (Real.sin θ) ^ 2 * Real.sin_sq_add_cos_sq φ + Real.sin_sq_add_cos_sq θ

@[simp, grind =] theorem unitTangentPhi_dot_self (φ : ℝ) :
    unitTangentPhi φ ⬝ᵥ unitTangentPhi φ = 1 := by
  rw [unitTangentPhi_def, Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]
  linear_combination Real.sin_sq_add_cos_sq φ

@[simp, grind =] theorem unitTangentPhi_dot_unitTangentTheta (θ φ : ℝ) :
    unitTangentPhi φ ⬝ᵥ unitTangentTheta θ φ = 0 := by
  rw [unitTangentPhi_def, unitTangentTheta_def, Matrix.vec3_dotProduct]
  dsimp only [Matrix.cons_val]; ring

@[simp, grind =] theorem unitTangentTheta_dot_unitTangentPhi (θ φ : ℝ) :
    unitTangentTheta θ φ ⬝ᵥ unitTangentPhi φ = 0 := by
  rw [dotProduct_comm, unitTangentPhi_dot_unitTangentTheta]

@[simp, grind =] theorem unitTangentPhi_dot_unitNormal (θ φ : ℝ) :
    unitTangentPhi φ ⬝ᵥ unitNormal θ φ = 0 := by
  rw [unitTangentPhi_def, unitNormal_def, Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]
  ring

@[simp, grind =] theorem unitNormal_dot_unitTangentPhi (θ φ : ℝ) :
    unitNormal θ φ ⬝ᵥ unitTangentPhi φ = 0 := by
  rw [dotProduct_comm, unitTangentPhi_dot_unitNormal]

@[simp, grind =] theorem unitTangentTheta_dot_unitNormal (θ φ : ℝ) :
    unitTangentTheta θ φ ⬝ᵥ unitNormal θ φ = 0 := by
  rw [unitTangentTheta_def, unitNormal_def, Matrix.vec3_dotProduct]; dsimp only [Matrix.cons_val]
  linear_combination -(Real.sin θ * Real.cos θ) * Real.sin_sq_add_cos_sq φ

@[simp, grind =] theorem unitNormal_dot_unitTangentTheta (θ φ : ℝ) :
    unitNormal θ φ ⬝ᵥ unitTangentTheta θ φ = 0 := by
  rw [dotProduct_comm, unitTangentTheta_dot_unitNormal]

/-- Right-handed cross product `e_φ × e_θ = n`. -/
@[simp, grind =] theorem unitTangentPhi_cross_unitTangentTheta (θ φ : ℝ) :
    unitTangentPhi φ ⨯₃ unitTangentTheta θ φ = unitNormal θ φ := by
  ext i; fin_cases i
  · simp [cross_apply, unitTangentPhi, unitTangentTheta, unitNormal]; ring
  · simp [cross_apply, unitTangentPhi, unitTangentTheta, unitNormal]; ring
  · dsimp [cross_apply, unitTangentPhi, unitTangentTheta, unitNormal]
    linear_combination Real.sin θ * Real.sin_sq_add_cos_sq φ

/-- Right-handed cross product `n × e_φ = e_θ`. -/
@[simp, grind =] theorem unitNormal_cross_unitTangentPhi (θ φ : ℝ) :
    unitNormal θ φ ⨯₃ unitTangentPhi φ = unitTangentTheta θ φ := by
  ext i; fin_cases i
  · simp [cross_apply, unitNormal, unitTangentPhi, unitTangentTheta]
  · simp [cross_apply, unitNormal, unitTangentPhi, unitTangentTheta]
  · dsimp [cross_apply, unitNormal, unitTangentPhi, unitTangentTheta]
    linear_combination Real.cos θ * Real.sin_sq_add_cos_sq φ

/-- Right-handed cross product `e_θ × n = e_φ`. -/
@[simp, grind =] theorem unitTangentTheta_cross_unitNormal (θ φ : ℝ) :
    unitTangentTheta θ φ ⨯₃ unitNormal θ φ = unitTangentPhi φ := by
  ext i; fin_cases i
  · dsimp [cross_apply, unitTangentTheta, unitNormal, unitTangentPhi]
    linear_combination -(Real.sin φ) * Real.sin_sq_add_cos_sq θ
  · dsimp [cross_apply, unitTangentTheta, unitNormal, unitTangentPhi]
    linear_combination Real.cos φ * Real.sin_sq_add_cos_sq θ
  · simp [cross_apply, unitTangentTheta, unitNormal, unitTangentPhi]; ring

/-- Reversed cross product `e_θ × e_φ = -n`. -/
@[simp, grind =] theorem unitTangentTheta_cross_unitTangentPhi (θ φ : ℝ) :
    unitTangentTheta θ φ ⨯₃ unitTangentPhi φ = -unitNormal θ φ := by
  rw [← cross_anticomm, unitTangentPhi_cross_unitTangentTheta]

/-- Reversed cross product `e_φ × n = -e_θ`. -/
@[simp, grind =] theorem unitTangentPhi_cross_unitNormal (θ φ : ℝ) :
    unitTangentPhi φ ⨯₃ unitNormal θ φ = -unitTangentTheta θ φ := by
  rw [← cross_anticomm, unitNormal_cross_unitTangentPhi]

/-- Reversed cross product `n × e_θ = -e_φ`. -/
@[simp, grind =] theorem unitNormal_cross_unitTangentTheta (θ φ : ℝ) :
    unitNormal θ φ ⨯₃ unitTangentTheta θ φ = -unitTangentPhi φ := by
  rw [← cross_anticomm, unitTangentTheta_cross_unitNormal]

/-! ### Metric Tensor and Inverse Metric Tensor -/

/-- First fundamental form `g_{ij} = diag(a², a² cos² θ)` in geographic coordinates
`(θ, φ)`. -/
@[expose] noncomputable def metricTensor (a θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![a ^ 2, a ^ 2 * (Real.cos θ) ^ 2]

theorem metricTensor_def (a θ : ℝ) :
    metricTensor a θ = Matrix.diagonal ![a ^ 2, a ^ 2 * (Real.cos θ) ^ 2] := rfl

/-- Inverse metric tensor `g^{ij} = diag((a²)⁻¹, (a² cos² θ)⁻¹)` in geographic
coordinates. -/
@[expose] noncomputable def invMetricTensor (a θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![(a ^ 2)⁻¹, (a ^ 2 * (Real.cos θ) ^ 2)⁻¹]

theorem invMetricTensor_def (a θ : ℝ) :
    invMetricTensor a θ = Matrix.diagonal ![(a ^ 2)⁻¹, (a ^ 2 * (Real.cos θ) ^ 2)⁻¹] := rfl

@[grind =] theorem coordBasisTheta_dot_self (a θ φ : ℝ) :
    coordBasisTheta a θ φ ⬝ᵥ coordBasisTheta a θ φ = a ^ 2 := by
  rw [coordBasisTheta_eq_smul, smul_dotProduct, dotProduct_smul, unitTangentTheta_dot_self]
  simp [sq]

@[grind =] theorem coordBasisPhi_dot_self (a θ φ : ℝ) :
    coordBasisPhi a θ φ ⬝ᵥ coordBasisPhi a θ φ = a ^ 2 * (Real.cos θ) ^ 2 := by
  rw [coordBasisPhi_eq_smul, smul_dotProduct, dotProduct_smul, unitTangentPhi_dot_self]
  simp [sq]; ring

theorem coordBasisTheta_dot_coordBasisPhi (a θ φ : ℝ) :
    coordBasisTheta a θ φ ⬝ᵥ coordBasisPhi a θ φ = 0 := by
  rw [coordBasisTheta_eq_smul, coordBasisPhi_eq_smul, smul_dotProduct, dotProduct_smul,
    unitTangentTheta_dot_unitTangentPhi]; simp

/-- The Gram matrix of `(coordBasisTheta, coordBasisPhi)` equals `metricTensor a θ`. -/
theorem gramMatrix_coordBasis_eq_metricTensor (a θ φ : ℝ) :
    Matrix.of (fun i j : Fin 2 ↦
      ![coordBasisTheta a θ φ, coordBasisPhi a θ φ] i ⬝ᵥ
        ![coordBasisTheta a θ φ, coordBasisPhi a θ φ] j) = metricTensor a θ := by
  ext i j; fin_cases i <;> fin_cases j
  · simp [metricTensor, sq]
  · simp [metricTensor]
  · simp [metricTensor, dotProduct_comm]
  · simp [metricTensor, sq]; ring

/-- Away from the poles (`Real.cos θ ≠ 0`) and for `a ≠ 0`,
`metricTensor a θ * invMetricTensor a θ = 1`. -/
theorem metricTensor_mul_invMetricTensor {a θ : ℝ} (ha : a ≠ 0) (hcos : Real.cos θ ≠ 0) :
    metricTensor a θ * invMetricTensor a θ = 1 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [metricTensor_def, invMetricTensor_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha2]; field_simp

/-- Away from the poles (`Real.cos θ ≠ 0`) and for `a ≠ 0`,
`invMetricTensor a θ * metricTensor a θ = 1`. -/
theorem invMetricTensor_mul_metricTensor {a θ : ℝ} (ha : a ≠ 0) (hcos : Real.cos θ ≠ 0) :
    invMetricTensor a θ * metricTensor a θ = 1 := by
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  rw [metricTensor_def, invMetricTensor_def, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [ha2]; field_simp

/-- The determinant of the spherical metric tensor equals `a ^ 4 * (Real.cos θ) ^ 2`. -/
@[simp, grind =] theorem det_metricTensor (a θ : ℝ) :
    (metricTensor a θ).det = a ^ 4 * (Real.cos θ) ^ 2 := by
  rw [metricTensor_def, Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-! ### Tangentiality and 90-Degree Spherical Rotation -/

/-- Predicate asserting that `v : Fin 3 → ℝ` is tangent to the sphere at `(θ, φ)`, i.e.,
orthogonal to `unitNormal θ φ`. -/
@[expose] def IsTangential (θ φ : ℝ) (v : Fin 3 → ℝ) : Prop := v ⬝ᵥ unitNormal θ φ = 0

theorem isTangential_def (θ φ : ℝ) (v : Fin 3 → ℝ) :
    IsTangential θ φ v ↔ v ⬝ᵥ unitNormal θ φ = 0 := Iff.rfl

@[simp, grind =] theorem isTangential_iff {θ φ : ℝ} {v : Fin 3 → ℝ} :
    IsTangential θ φ v ↔ v ⬝ᵥ unitNormal θ φ = 0 := Iff.rfl

theorem isTangential_zero (θ φ : ℝ) : IsTangential θ φ 0 := by simp

theorem isTangential_unitTangentTheta (θ φ : ℝ) :
    IsTangential θ φ (unitTangentTheta θ φ) := unitTangentTheta_dot_unitNormal θ φ

theorem isTangential_unitTangentPhi (θ φ : ℝ) :
    IsTangential θ φ (unitTangentPhi φ) := unitTangentPhi_dot_unitNormal θ φ

theorem isTangential_add {θ φ : ℝ} {u v : Fin 3 → ℝ}
    (hu : IsTangential θ φ u) (hv : IsTangential θ φ v) : IsTangential θ φ (u + v) := by
  rw [isTangential_iff] at hu hv ⊢; simp [add_dotProduct, hu, hv]

theorem isTangential_smul {θ φ : ℝ} (c : ℝ) {v : Fin 3 → ℝ} (hv : IsTangential θ φ v) :
    IsTangential θ φ (c • v) := by
  rw [isTangential_iff] at hv ⊢; simp [smul_dotProduct, hv]

theorem isTangential_neg {θ φ : ℝ} {v : Fin 3 → ℝ} (hv : IsTangential θ φ v) :
    IsTangential θ φ (-v) := by
  rw [isTangential_iff] at hv ⊢; simp [neg_dotProduct, hv]

/-- Non-vacuity and non-tautology witness for `Geometry.Sphere.IsTangential` on `Fin 3 → ℝ`. -/
theorem exists_isTangential_and_not_isTangential (θ φ : ℝ) :
    ∃ u v : Fin 3 → ℝ, IsTangential θ φ u ∧ ¬ IsTangential θ φ v :=
  ⟨unitTangentPhi φ, unitNormal θ φ, isTangential_unitTangentPhi θ φ, by
    rw [isTangential_iff, unitNormal_dot_self]; exact one_ne_zero⟩

/-- Every vector in `ℝ³` expands in the orthonormal triad
`(unitTangentPhi φ, unitTangentTheta θ φ, unitNormal θ φ)`. -/
theorem eq_triad_expansion (θ φ : ℝ) (v : Fin 3 → ℝ) :
    v = (v ⬝ᵥ unitTangentPhi φ) • unitTangentPhi φ +
      (v ⬝ᵥ unitTangentTheta θ φ) • unitTangentTheta θ φ +
      (v ⬝ᵥ unitNormal θ φ) • unitNormal θ φ := by
  ext i; fin_cases i <;>
    simp only [unitTangentPhi, unitTangentTheta, unitNormal, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.vec3_dotProduct, Matrix.cons_val, Fin.mk_zero, Fin.mk_one,
      Fin.reduceFinMk]
  · linear_combination -v 0 * Real.sin_sq_add_cos_sq φ -
      (v 0 * Real.cos φ ^ 2 + v 1 * Real.sin φ * Real.cos φ) * Real.sin_sq_add_cos_sq θ
  · linear_combination -v 1 * Real.sin_sq_add_cos_sq φ -
      (v 1 * Real.sin φ ^ 2 + v 0 * Real.sin φ * Real.cos φ) * Real.sin_sq_add_cos_sq θ
  · linear_combination -v 2 * Real.sin_sq_add_cos_sq θ

/-- Tangential expansion: any tangential vector expands in `(unitTangentPhi, unitTangentTheta)`. -/
theorem eq_tangential_expansion {θ φ : ℝ} {v : Fin 3 → ℝ} (hv : IsTangential θ φ v) :
    v = (v ⬝ᵥ unitTangentPhi φ) • unitTangentPhi φ +
      (v ⬝ᵥ unitTangentTheta θ φ) • unitTangentTheta θ φ := by
  have h := eq_triad_expansion θ φ v
  rwa [isTangential_iff.1 hv, zero_smul, add_zero] at h

/-- Dot product of a tangential vector `v` with any vector `w` expands in the tangent frame. -/
theorem dotProduct_eq_tangential {θ φ : ℝ} {v : Fin 3 → ℝ} (hv : IsTangential θ φ v)
    (w : Fin 3 → ℝ) :
    v ⬝ᵥ w = (v ⬝ᵥ unitTangentPhi φ) * (w ⬝ᵥ unitTangentPhi φ) +
      (v ⬝ᵥ unitTangentTheta θ φ) * (w ⬝ᵥ unitTangentTheta θ φ) := by
  conv_lhs => rw [eq_tangential_expansion hv]
  simp only [add_dotProduct, smul_dotProduct, smul_eq_mul, dotProduct_comm (unitTangentPhi φ),
    dotProduct_comm (unitTangentTheta θ φ)]

/-- Applying `unitNormal θ φ ⨯₃ ·` twice to a tangential vector negates it
(`90°` rotation). -/
theorem unitNormal_cross_unitNormal_cross {θ φ : ℝ} {v : Fin 3 → ℝ}
    (hv : IsTangential θ φ v) :
    unitNormal θ φ ⨯₃ (unitNormal θ φ ⨯₃ v) = -v := by
  rw [cross_cross_eq_smul_sub_smul', dotProduct_comm (unitNormal θ φ) v, isTangential_iff.1 hv,
    zero_smul, unitNormal_dot_self, one_smul, zero_sub]

/-- For every vector `v`, `unitNormal θ φ ⨯₃ v` is tangential at `(θ, φ)`. -/
theorem isTangential_unitNormal_cross (θ φ : ℝ) (v : Fin 3 → ℝ) :
    IsTangential θ φ (unitNormal θ φ ⨯₃ v) := by
  rw [isTangential_iff, dotProduct_comm, dot_self_cross]

/-- The rotated vector `unitNormal θ φ ⨯₃ v` is orthogonal to `v`. -/
@[simp] theorem unitNormal_cross_dot_self (θ φ : ℝ) (v : Fin 3 → ℝ) :
    (unitNormal θ φ ⨯₃ v) ⬝ᵥ v = 0 := by rw [dotProduct_comm, dot_cross_self]

/-- The `90°` spherical rotation `v ↦ unitNormal θ φ ⨯₃ v` preserves squared norm on
tangential vectors. -/
theorem unitNormal_cross_dot_unitNormal_cross {θ φ : ℝ} {v : Fin 3 → ℝ}
    (hv : IsTangential θ φ v) :
    (unitNormal θ φ ⨯₃ v) ⬝ᵥ (unitNormal θ φ ⨯₃ v) = v ⬝ᵥ v := by
  rw [cross_dot_cross, unitNormal_dot_self, one_mul, dotProduct_comm (unitNormal θ φ) v,
    isTangential_iff.1 hv, mul_zero, sub_zero]

/-! ### Spherical Surface Differential Operators -/

/-- Spherical surface gradient `∇_S f` on the sphere of radius `a` in geographic coordinates. -/
@[expose] noncomputable def sphericalGrad (a : ℝ) (f : ℝ → ℝ → ℝ)
    (θ φ : ℝ) : Fin 3 → ℝ :=
  (a⁻¹ * deriv (fun θ' ↦ f θ' φ) θ) • unitTangentTheta θ φ +
    ((a * Real.cos θ)⁻¹ * deriv (fun φ' ↦ f θ φ') φ) • unitTangentPhi φ

theorem sphericalGrad_def (a : ℝ) (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphericalGrad a f θ φ =
      (a⁻¹ * deriv (fun θ' ↦ f θ' φ) θ) • unitTangentTheta θ φ +
        ((a * Real.cos θ)⁻¹ * deriv (fun φ' ↦ f θ φ') φ) • unitTangentPhi φ := rfl

/-- Spherical skew gradient `∇_S^⊥ ψ = n × ∇_S ψ` on the sphere of radius `a`. -/
@[expose] noncomputable def sphericalSkewGrad (a : ℝ) (ψ : ℝ → ℝ → ℝ)
    (θ φ : ℝ) : Fin 3 → ℝ :=
  unitNormal θ φ ⨯₃ sphericalGrad a ψ θ φ

theorem sphericalSkewGrad_def (a : ℝ) (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphericalSkewGrad a ψ θ φ = unitNormal θ φ ⨯₃ sphericalGrad a ψ θ φ := rfl

/-- Spherical surface divergence `∇_S · V` on the sphere of radius `a` in geographic
coordinates. -/
@[expose] noncomputable def sphericalDiv (a : ℝ) (V : ℝ → ℝ → Fin 3 → ℝ)
    (θ φ : ℝ) : ℝ :=
  (a * Real.cos θ)⁻¹ *
    (deriv (fun θ' ↦ (V θ' φ ⬝ᵥ unitTangentTheta θ' φ) * Real.cos θ') θ +
      deriv (fun φ' ↦ V θ φ' ⬝ᵥ unitTangentPhi φ') φ)

theorem sphericalDiv_def (a : ℝ) (V : ℝ → ℝ → Fin 3 → ℝ) (θ φ : ℝ) :
    sphericalDiv a V θ φ =
      (a * Real.cos θ)⁻¹ *
        (deriv (fun θ' ↦ (V θ' φ ⬝ᵥ unitTangentTheta θ' φ) * Real.cos θ') θ +
          deriv (fun φ' ↦ V θ φ' ⬝ᵥ unitTangentPhi φ') φ) := rfl

/-- Normal component of the spherical curl `(∇_S × V) · n` (relative vorticity) on the sphere of
radius `a` in geographic coordinates. -/
@[expose] noncomputable def normalVorticity (a : ℝ) (V : ℝ → ℝ → Fin 3 → ℝ)
    (θ φ : ℝ) : ℝ :=
  (a * Real.cos θ)⁻¹ *
    (deriv (fun φ' ↦ V θ φ' ⬝ᵥ unitTangentTheta θ φ') φ -
      deriv (fun θ' ↦ (V θ' φ ⬝ᵥ unitTangentPhi φ) * Real.cos θ') θ)

theorem normalVorticity_def (a : ℝ) (V : ℝ → ℝ → Fin 3 → ℝ) (θ φ : ℝ) :
    normalVorticity a V θ φ =
      (a * Real.cos θ)⁻¹ *
        (deriv (fun φ' ↦ V θ φ' ⬝ᵥ unitTangentTheta θ φ') φ -
          deriv (fun θ' ↦ (V θ' φ ⬝ᵥ unitTangentPhi φ) * Real.cos θ') θ) := rfl

/-- The spherical gradient is tangential at every `(θ, φ)`. -/
theorem isTangential_sphericalGrad (a : ℝ) (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    IsTangential θ φ (sphericalGrad a f θ φ) :=
  isTangential_add (isTangential_smul _ (isTangential_unitTangentTheta θ φ))
    (isTangential_smul _ (isTangential_unitTangentPhi θ φ))

/-- The spherical skew gradient is tangential at every `(θ, φ)`. -/
theorem isTangential_sphericalSkewGrad (a : ℝ) (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    IsTangential θ φ (sphericalSkewGrad a ψ θ φ) :=
  isTangential_unitNormal_cross θ φ (sphericalGrad a ψ θ φ)

@[simp, grind =] theorem sphericalGrad_dot_unitTangentTheta
    (a : ℝ) (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphericalGrad a f θ φ ⬝ᵥ unitTangentTheta θ φ =
      a⁻¹ * deriv (fun θ' ↦ f θ' φ) θ := by
  simp [sphericalGrad_def, add_dotProduct, smul_dotProduct]

@[simp, grind =] theorem sphericalGrad_dot_unitTangentPhi
    (a : ℝ) (f : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphericalGrad a f θ φ ⬝ᵥ unitTangentPhi φ =
      (a * Real.cos θ)⁻¹ * deriv (fun φ' ↦ f θ φ') φ := by
  simp [sphericalGrad_def, add_dotProduct, smul_dotProduct]

/-- The spherical gradient of a constant function vanishes. -/
@[simp] theorem sphericalGrad_const (a c θ φ : ℝ) :
    sphericalGrad a (fun _ _ ↦ c) θ φ = 0 := by
  simp [sphericalGrad_def]

/-- Additivity of the spherical gradient at a point where partial derivatives exist. -/
theorem sphericalGrad_add {a θ φ : ℝ} {f g : ℝ → ℝ → ℝ}
    (hfθ : DifferentiableAt ℝ (fun θ' ↦ f θ' φ) θ)
    (hgθ : DifferentiableAt ℝ (fun θ' ↦ g θ' φ) θ)
    (hfφ : DifferentiableAt ℝ (fun φ' ↦ f θ φ') φ)
    (hgφ : DifferentiableAt ℝ (fun φ' ↦ g θ φ') φ) :
    sphericalGrad a (fun θ' φ' ↦ f θ' φ' + g θ' φ') θ φ =
      sphericalGrad a f θ φ + sphericalGrad a g θ φ := by
  rw [sphericalGrad_def, sphericalGrad_def, sphericalGrad_def,
    deriv_fun_add hfθ hgθ, deriv_fun_add hfφ hgφ]
  simp only [mul_add, add_smul]; abel

/-- Scalar homogeneity of the spherical gradient. -/
theorem sphericalGrad_smul (a c θ φ : ℝ) (f : ℝ → ℝ → ℝ) :
    sphericalGrad a (fun θ' φ' ↦ c * f θ' φ') θ φ = c • sphericalGrad a f θ φ := by
  rw [sphericalGrad_def, sphericalGrad_def, deriv_const_mul_field, deriv_const_mul_field,
    smul_add, smul_smul, smul_smul]; ring_nf

/-- Leibniz product rule for the spherical gradient. -/
theorem sphericalGrad_mul {a θ φ : ℝ} {f g : ℝ → ℝ → ℝ}
    (hfθ : DifferentiableAt ℝ (fun θ' ↦ f θ' φ) θ)
    (hgθ : DifferentiableAt ℝ (fun θ' ↦ g θ' φ) θ)
    (hfφ : DifferentiableAt ℝ (fun φ' ↦ f θ φ') φ)
    (hgφ : DifferentiableAt ℝ (fun φ' ↦ g θ φ') φ) :
    sphericalGrad a (fun θ' φ' ↦ f θ' φ' * g θ' φ') θ φ =
      f θ φ • sphericalGrad a g θ φ + g θ φ • sphericalGrad a f θ φ := by
  rw [sphericalGrad_def, sphericalGrad_def, sphericalGrad_def,
    deriv_fun_mul hfθ hgθ, deriv_fun_mul hfφ hgφ]
  ext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Explicit expansion of `sphericalSkewGrad a ψ θ φ` in the orthonormal tangent frame. -/
theorem sphericalSkewGrad_eq (a : ℝ) (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphericalSkewGrad a ψ θ φ =
      (-(a⁻¹ * deriv (fun θ' ↦ ψ θ' φ) θ)) • unitTangentPhi φ +
        ((a * Real.cos θ)⁻¹ * deriv (fun φ' ↦ ψ θ φ') φ) • unitTangentTheta θ φ := by
  rw [sphericalSkewGrad_def, sphericalGrad_def, map_add, map_smul, map_smul,
    unitNormal_cross_unitTangentTheta, unitNormal_cross_unitTangentPhi, smul_neg, ← neg_smul]

/-- Eastward component of `sphericalSkewGrad a ψ θ φ`. -/
@[simp, grind =] theorem sphericalSkewGrad_dot_unitTangentPhi
    (a : ℝ) (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphericalSkewGrad a ψ θ φ ⬝ᵥ unitTangentPhi φ =
      -(a⁻¹ * deriv (fun θ' ↦ ψ θ' φ) θ) := by
  rw [sphericalSkewGrad_eq]; simp [add_dotProduct, smul_dotProduct]

/-- Northward component of `sphericalSkewGrad a ψ θ φ`. -/
@[simp, grind =] theorem sphericalSkewGrad_dot_unitTangentTheta
    (a : ℝ) (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphericalSkewGrad a ψ θ φ ⬝ᵥ unitTangentTheta θ φ =
      (a * Real.cos θ)⁻¹ * deriv (fun φ' ↦ ψ θ φ') φ := by
  rw [sphericalSkewGrad_eq]; simp [add_dotProduct, smul_dotProduct]

@[simp] theorem sphericalSkewGrad_dot_sphericalGrad
    (a : ℝ) (ψ : ℝ → ℝ → ℝ) (θ φ : ℝ) :
    sphericalSkewGrad a ψ θ φ ⬝ᵥ sphericalGrad a ψ θ φ = 0 :=
  unitNormal_cross_dot_self θ φ (sphericalGrad a ψ θ φ)

/-- Product rule `∇_S · (f V) = (∇_S f) · V + f (∇_S · V)` for a tangential vector field
`V` away from the poles (`Real.cos θ ≠ 0`). -/
theorem sphericalDiv_mul {a θ φ : ℝ} {f : ℝ → ℝ → ℝ}
    {V : ℝ → ℝ → Fin 3 → ℝ}
    (hcos : Real.cos θ ≠ 0) (hV : IsTangential θ φ (V θ φ))
    (hfθ : DifferentiableAt ℝ (fun θ' ↦ f θ' φ) θ)
    (hfφ : DifferentiableAt ℝ (fun φ' ↦ f θ φ') φ)
    (hVθ : DifferentiableAt ℝ (fun θ' ↦ V θ' φ ⬝ᵥ unitTangentTheta θ' φ) θ)
    (hVφ : DifferentiableAt ℝ (fun φ' ↦ V θ φ' ⬝ᵥ unitTangentPhi φ') φ) :
    sphericalDiv a (fun θ' φ' ↦ f θ' φ' • V θ' φ') θ φ =
      sphericalGrad a f θ φ ⬝ᵥ V θ φ + f θ φ * sphericalDiv a V θ φ := by
  have hθ_eq :
      (fun θ' ↦ (f θ' φ • V θ' φ ⬝ᵥ unitTangentTheta θ' φ) * Real.cos θ') =
        fun θ' ↦ f θ' φ * ((V θ' φ ⬝ᵥ unitTangentTheta θ' φ) * Real.cos θ') := by
    ext θ'; simp [smul_dotProduct, mul_assoc]
  have hφ_eq : (fun φ' ↦ f θ φ' • V θ φ' ⬝ᵥ unitTangentPhi φ') =
      fun φ' ↦ f θ φ' * (V θ φ' ⬝ᵥ unitTangentPhi φ') := by
    ext φ'; simp [smul_dotProduct]
  have hVθc : DifferentiableAt ℝ
      (fun θ' ↦ (V θ' φ ⬝ᵥ unitTangentTheta θ' φ) * Real.cos θ') θ :=
    hVθ.mul Real.differentiableAt_cos
  have hgrad : sphericalGrad a f θ φ ⬝ᵥ V θ φ =
      (V θ φ ⬝ᵥ unitTangentPhi φ) *
          ((a * Real.cos θ)⁻¹ * deriv (fun φ' ↦ f θ φ') φ) +
        (V θ φ ⬝ᵥ unitTangentTheta θ φ) * (a⁻¹ * deriv (fun θ' ↦ f θ' φ) θ) := by
    rw [dotProduct_comm, dotProduct_eq_tangential hV, sphericalGrad_dot_unitTangentPhi,
      sphericalGrad_dot_unitTangentTheta]
  rw [sphericalDiv_def, hθ_eq, hφ_eq, deriv_fun_mul hfθ hVθc, deriv_fun_mul hfφ hVφ, hgrad,
    sphericalDiv_def]
  have hcancel : (a * Real.cos θ)⁻¹ * Real.cos θ = a⁻¹ := by
    rw [mul_inv, mul_assoc, inv_mul_cancel₀ hcos, mul_one]
  linear_combination
    deriv (fun θ' ↦ f θ' φ) θ * (V θ φ ⬝ᵥ unitTangentTheta θ φ) * hcancel

private lemma deriv_deriv_swap {f : ℝ → ℝ → ℝ} {θ φ : ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (θ, φ)) :
    deriv (fun θ' ↦ deriv (fun φ' ↦ f θ' φ') φ) θ =
      deriv (fun φ' ↦ deriv (fun θ' ↦ f θ' φ') θ) φ := by
  let F : ℝ × ℝ → ℝ := Function.uncurry f
  have hF : ContDiffAt ℝ 2 F (θ, φ) := hf
  have hdiff_nhds : ∀ᶠ p in nhds (θ, φ), DifferentiableAt ℝ F p := by
    obtain ⟨u, hu, h'u⟩ := hF.contDiffOn le_rfl (by simp)
    rcases mem_nhds_iff.1 hu with ⟨v, vu, hv_open, hpv⟩
    filter_upwards [hv_open.mem_nhds hpv] with p hp
    exact ((h'u.mono vu p hp).contDiffAt (hv_open.mem_nhds hp)).differentiableAt two_ne_zero
  have hfderiv_diff : DifferentiableAt ℝ (fderiv ℝ F) (θ, φ) :=
    (hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h_e1 : HasDerivAt (fun θ' : ℝ ↦ (θ', φ)) ((1 : ℝ), (0 : ℝ)) θ :=
    HasDerivAt.prodMk (hasDerivAt_id θ) (hasDerivAt_const θ φ)
  have h_e2 : HasDerivAt (fun φ' : ℝ ↦ (θ, φ')) ((0 : ℝ), (1 : ℝ)) φ :=
    HasDerivAt.prodMk (hasDerivAt_const φ θ) (hasDerivAt_id φ)
  have h_eq1 : (fun θ' ↦ deriv (fun φ' ↦ f θ' φ') φ) =ᶠ[nhds θ]
      fun θ' ↦ fderiv ℝ F (θ', φ) (0, 1) := by
    filter_upwards [h_e1.continuousAt.eventually hdiff_nhds] with θ' hθ'
    exact (hθ'.hasFDerivAt.comp_hasDerivAt φ
      (HasDerivAt.prodMk (hasDerivAt_const φ θ') (hasDerivAt_id φ))).deriv
  have h_eq2 : (fun φ' ↦ deriv (fun θ' ↦ f θ' φ') θ) =ᶠ[nhds φ]
      fun φ' ↦ fderiv ℝ F (θ, φ') (1, 0) := by
    filter_upwards [h_e2.continuousAt.eventually hdiff_nhds] with φ' hφ'
    exact (hφ'.hasFDerivAt.comp_hasDerivAt θ
      (HasDerivAt.prodMk (hasDerivAt_id θ) (hasDerivAt_const θ φ'))).deriv
  have hd1 : HasDerivAt (fun θ' ↦ fderiv ℝ F (θ', φ) (0, 1))
      ((fderiv ℝ (fderiv ℝ F) (θ, φ) (1, 0)) (0, 1)) θ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivAt θ
      (hfderiv_diff.hasFDerivAt.comp_hasDerivAt θ h_e1)
  have hd2 : HasDerivAt (fun φ' ↦ fderiv ℝ F (θ, φ') (1, 0))
      ((fderiv ℝ (fderiv ℝ F) (θ, φ) (0, 1)) (1, 0)) φ :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivAt φ
      (hfderiv_diff.hasFDerivAt.comp_hasDerivAt φ h_e2)
  rw [h_eq1.deriv_eq, h_eq2.deriv_eq, hd1.deriv, hd2.deriv]
  exact (hF.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- Exact divergence-free identity: for any `C²` streamfunction `ψ`, the spherical divergence of
`sphericalSkewGrad a ψ` vanishes. -/
theorem sphericalDiv_sphericalSkewGrad_eq_zero {a θ φ : ℝ} {ψ : ℝ → ℝ → ℝ}
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (θ, φ)) :
    sphericalDiv a (sphericalSkewGrad a ψ) θ φ = 0 := by
  by_cases hcos : Real.cos θ = 0
  · simp [sphericalDiv_def, hcos]
  · have h_ev :
        (fun θ' ↦ (sphericalSkewGrad a ψ θ' φ ⬝ᵥ
            unitTangentTheta θ' φ) * Real.cos θ') =ᶠ[nhds θ]
          fun θ' ↦ a⁻¹ * deriv (fun φ' ↦ ψ θ' φ') φ := by
      filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hcos] with θ' hθ'
      rw [sphericalSkewGrad_dot_unitTangentTheta]; field_simp [hθ']
    have h_phi : (fun φ' ↦ sphericalSkewGrad a ψ θ φ' ⬝ᵥ unitTangentPhi φ') =
        fun φ' ↦ -(a⁻¹ * deriv (fun θ' ↦ ψ θ' φ') θ) := by
      ext φ'; exact sphericalSkewGrad_dot_unitTangentPhi a ψ θ φ'
    rw [sphericalDiv_def, h_ev.deriv_eq, h_phi, deriv.fun_neg, deriv_const_mul_field,
      deriv_const_mul_field, deriv_deriv_swap hψ]; ring

/-- Exact curl-free identity: for any `C²` scalar potential `f`, the normal vorticity of
`sphericalGrad a f` vanishes. -/
theorem normalVorticity_sphericalGrad_eq_zero {a θ φ : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 (Function.uncurry f) (θ, φ)) :
    normalVorticity a (sphericalGrad a f) θ φ = 0 := by
  by_cases hcos : Real.cos θ = 0
  · simp [normalVorticity_def, hcos]
  · have h_ev :
        (fun θ' ↦
          (sphericalGrad a f θ' φ ⬝ᵥ unitTangentPhi φ) * Real.cos θ') =ᶠ[nhds θ]
          fun θ' ↦ a⁻¹ * deriv (fun φ' ↦ f θ' φ') φ := by
      filter_upwards [Real.continuous_cos.continuousAt.eventually_ne hcos] with θ' hθ'
      rw [sphericalGrad_dot_unitTangentPhi]; field_simp [hθ']
    have h_phi : (fun φ' ↦ sphericalGrad a f θ φ' ⬝ᵥ unitTangentTheta θ φ') =
        fun φ' ↦ a⁻¹ * deriv (fun θ' ↦ f θ' φ') θ := by
      ext φ'; exact sphericalGrad_dot_unitTangentTheta a f θ φ'
    rw [normalVorticity_def, h_ev.deriv_eq, h_phi, deriv_const_mul_field, deriv_const_mul_field,
      deriv_deriv_swap hf]; ring

/-- Relating normal vorticity and surface divergence via the `90°` rotation:
`∇_S · (n × V) = -normalVorticity a V`. -/
theorem sphericalDiv_unitNormal_cross_eq_neg_normalVorticity
    (a : ℝ) (V : ℝ → ℝ → Fin 3 → ℝ) (θ φ : ℝ) :
    sphericalDiv a (fun θ' φ' ↦ unitNormal θ' φ' ⨯₃ V θ' φ') θ φ =
      -normalVorticity a V θ φ := by
  have h1 :
      (fun θ' ↦
        ((unitNormal θ' φ ⨯₃ V θ' φ) ⬝ᵥ unitTangentTheta θ' φ) * Real.cos θ') =
        fun θ' ↦ (V θ' φ ⬝ᵥ unitTangentPhi φ) * Real.cos θ' := by
    ext θ'; rw [dotProduct_comm, ← triple_product_permutation, unitTangentTheta_cross_unitNormal]
  have h2 : (fun φ' ↦ (unitNormal θ φ' ⨯₃ V θ φ') ⬝ᵥ unitTangentPhi φ') =
      fun φ' ↦ -(V θ φ' ⬝ᵥ unitTangentTheta θ φ') := by
    ext φ'
    rw [dotProduct_comm, ← triple_product_permutation, unitTangentPhi_cross_unitNormal,
      dotProduct_neg]
  rw [sphericalDiv_def, normalVorticity_def, h1, h2, deriv.fun_neg]; ring

/-! ### Spherical Surface Integral, Divergence Theorem, and Integration by Parts -/

/-- Surface integral `∫_{-π/2}^{π/2} ∫_0^{2π} f(θ, φ) a² cos θ dφ dθ` over the sphere
of radius `a`. -/
@[expose] noncomputable def sphericalSurfaceIntegral (a : ℝ) (f : ℝ → ℝ → ℝ) : ℝ :=
  ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
    ∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ * (a ^ 2 * Real.cos θ)

theorem sphericalSurfaceIntegral_def (a : ℝ) (f : ℝ → ℝ → ℝ) :
    sphericalSurfaceIntegral a f =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        ∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ * (a ^ 2 * Real.cos θ) := rfl

/-- Surface integral of a constant `c` over the sphere of radius `a` equals
`4 * π * a ^ 2 * c`. -/
@[simp] theorem sphericalSurfaceIntegral_const (a c : ℝ) :
    sphericalSurfaceIntegral a (fun _ _ ↦ c) = 4 * Real.pi * a ^ 2 * c := by
  rw [sphericalSurfaceIntegral_def]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hpull : (fun θ ↦ 2 * Real.pi * (c * (a ^ 2 * Real.cos θ))) =
      fun θ ↦ (2 * Real.pi * c * a ^ 2) * Real.cos θ := by ext θ; ring
  have hcos_int : ∫ x in (-Real.pi / 2)..(Real.pi / 2), Real.cos x = 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_sin x)
      (Real.continuous_cos.intervalIntegrable (-Real.pi / 2) (Real.pi / 2)),
      Real.sin_pi_div_two, neg_div, Real.sin_neg, Real.sin_pi_div_two]; ring
  rw [hpull, intervalIntegral.integral_const_mul, hcos_int]; ring

theorem sphericalSurfaceIntegral_zero (a : ℝ) :
    sphericalSurfaceIntegral a (fun _ _ ↦ 0) = 0 := by simp [sphericalSurfaceIntegral_const]

/-- Negation linearity of the spherical surface integral. -/
theorem sphericalSurfaceIntegral_neg (a : ℝ) (f : ℝ → ℝ → ℝ) :
    sphericalSurfaceIntegral a (fun θ φ ↦ -f θ φ) = -sphericalSurfaceIntegral a f := by
  simp only [sphericalSurfaceIntegral_def, neg_mul, intervalIntegral.integral_neg]

/-- Scalar homogeneity of the spherical surface integral. -/
theorem sphericalSurfaceIntegral_smul (a c : ℝ) (f : ℝ → ℝ → ℝ) :
    sphericalSurfaceIntegral a (fun θ φ ↦ c * f θ φ) = c * sphericalSurfaceIntegral a f := by
  simp only [sphericalSurfaceIntegral_def, mul_assoc, intervalIntegral.integral_const_mul]

/-- Additivity of the spherical surface integral under inner and outer interval integrability. -/
theorem sphericalSurfaceIntegral_add {a : ℝ} {f g : ℝ → ℝ → ℝ}
    (hfφ : ∀ θ ∈ Set.uIcc (-Real.pi / 2) (Real.pi / 2),
      IntervalIntegrable (fun φ ↦ f θ φ * (a ^ 2 * Real.cos θ))
        MeasureTheory.volume 0 (2 * Real.pi))
    (hgφ : ∀ θ ∈ Set.uIcc (-Real.pi / 2) (Real.pi / 2),
      IntervalIntegrable (fun φ ↦ g θ φ * (a ^ 2 * Real.cos θ))
        MeasureTheory.volume 0 (2 * Real.pi))
    (hfθ : IntervalIntegrable
      (fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), f θ φ * (a ^ 2 * Real.cos θ))
      MeasureTheory.volume (-Real.pi / 2) (Real.pi / 2))
    (hgθ : IntervalIntegrable
      (fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), g θ φ * (a ^ 2 * Real.cos θ))
      MeasureTheory.volume (-Real.pi / 2) (Real.pi / 2)) :
    sphericalSurfaceIntegral a (fun θ φ ↦ f θ φ + g θ φ) =
      sphericalSurfaceIntegral a f + sphericalSurfaceIntegral a g := by
  rw [sphericalSurfaceIntegral_def, sphericalSurfaceIntegral_def, sphericalSurfaceIntegral_def,
    ← intervalIntegral.integral_add hfθ hgθ]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  simp only [add_mul]; exact intervalIntegral.integral_add (hfφ θ hθ) (hgφ θ hθ)

private lemma intervalIntegral_integral_swap {a₁ b₁ a₂ b₂ : ℝ}
    (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) {g : ℝ → ℝ → ℝ}
    (hg : MeasureTheory.IntegrableOn (Function.uncurry g)
      (Set.Ioc a₁ b₁ ×ˢ Set.Ioc a₂ b₂) (MeasureTheory.volume.prod MeasureTheory.volume)) :
    ∫ x in a₁..b₁, ∫ y in a₂..b₂, g x y =
      ∫ y in a₂..b₂, ∫ x in a₁..b₁, g x y := by
  simp only [intervalIntegral.integral_of_le h₁, intervalIntegral.integral_of_le h₂]
  have hprod : MeasureTheory.Integrable (Function.uncurry g)
      ((MeasureTheory.volume.restrict (Set.Ioc a₁ b₁)).prod
        (MeasureTheory.volume.restrict (Set.Ioc a₂ b₂))) := by
    rwa [MeasureTheory.Measure.prod_restrict]
  exact MeasureTheory.integral_integral_swap hprod

/-- Spherical divergence theorem: the surface integral of `sphericalDiv a V` over the sphere of
radius `a` vanishes for every differentiable, `2π`-periodic (in longitude) vector field `V` whose
component derivatives satisfy the Fubini and interval integrability conditions. -/
theorem sphericalSurfaceIntegral_sphericalDiv_eq_zero {a : ℝ} {V : ℝ → ℝ → Fin 3 → ℝ}
    (hθ : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      DifferentiableAt ℝ (fun θ' ↦ V θ' φ ⬝ᵥ unitTangentTheta θ' φ) θ)
    (hφ : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      DifferentiableAt ℝ (fun φ' ↦ V θ φ' ⬝ᵥ unitTangentPhi φ') φ)
    (hper : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), V θ (2 * Real.pi) = V θ 0)
    (hintθ : MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦
        deriv (fun θ' ↦ (V θ' p.2 ⬝ᵥ unitTangentTheta θ' p.2) * Real.cos θ') p.1)
      (Set.Ioc (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
      (MeasureTheory.volume.prod MeasureTheory.volume))
    (hintφ : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      IntervalIntegrable (fun φ' ↦ deriv (fun φ'' ↦ V θ φ'' ⬝ᵥ unitTangentPhi φ'') φ')
        MeasureTheory.volume 0 (2 * Real.pi)) :
    sphericalSurfaceIntegral a (sphericalDiv a V) = 0 := by
  by_cases ha : a = 0
  · simp [sphericalSurfaceIntegral_def, ha]
  have hleθ : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hleφ : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  let dθ : ℝ → ℝ → ℝ :=
    fun θ φ ↦ deriv (fun θ' ↦ (V θ' φ ⬝ᵥ unitTangentTheta θ' φ) * Real.cos θ') θ
  let dφ : ℝ → ℝ → ℝ :=
    fun θ φ ↦ deriv (fun φ' ↦ V θ φ' ⬝ᵥ unitTangentPhi φ') φ
  have hintθ' : MeasureTheory.IntegrableOn (Function.uncurry dθ)
      (Set.Ioc (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
      (MeasureTheory.volume.prod MeasureTheory.volume) := hintθ
  have hprod : MeasureTheory.Integrable (Function.uncurry dθ)
      ((MeasureTheory.volume.restrict (Set.Ioc (-Real.pi / 2) (Real.pi / 2))).prod
        (MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))) := by
    rwa [MeasureTheory.Measure.prod_restrict]
  have h_ae_ne : ∀ᵐ θ ∂MeasureTheory.volume, θ ≠ Real.pi / 2 := by
    rw [MeasureTheory.ae_iff]; simp
  have h_inner_zero : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      ∫ φ in (0 : ℝ)..(2 * Real.pi), dφ θ φ = 0 := by
    intro θ hθ_mem
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun φ' ↦ V θ φ' ⬝ᵥ unitTangentPhi φ') (f' := fun φ' ↦ dφ θ φ')
      (fun φ' hφ' ↦ (hφ θ hθ_mem φ' (by rwa [Set.uIcc_of_le hleφ] at hφ')).hasDerivAt)
      (hintφ θ hθ_mem)
    have hphi_per : unitTangentPhi (2 * Real.pi) = unitTangentPhi 0 := by simp [unitTangentPhi]
    rw [hftc, hper θ hθ_mem, hphi_per, sub_self]
  have h_congr : sphericalSurfaceIntegral a (sphericalDiv a V) =
      ∫ θ in (-Real.pi / 2)..(Real.pi / 2),
        ∫ φ in (0 : ℝ)..(2 * Real.pi), a * dθ θ φ := by
    rw [sphericalSurfaceIntegral_def]
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae_right := (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).1 hprod.prod_right_ae
    filter_upwards [h_ae_right, h_ae_ne] with θ hθ_int hθ_ne hθ_mem
    rw [Set.uIoc_of_le hleθ] at hθ_mem
    have hcos : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1], lt_of_le_of_ne hθ_mem.2 hθ_ne⟩).ne'
    have hcancel : (a * Real.cos θ)⁻¹ * (a ^ 2 * Real.cos θ) = a := by field_simp [ha, hcos]
    have hfun : (fun φ ↦ sphericalDiv a V θ φ * (a ^ 2 * Real.cos θ)) =
        fun φ ↦ a * dθ θ φ + a * dφ θ φ := by
      ext φ; rw [sphericalDiv_def]; linear_combination (dθ θ φ + dφ θ φ) * hcancel
    have h1 : IntervalIntegrable (fun φ ↦ dθ θ φ) MeasureTheory.volume 0 (2 * Real.pi) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hleφ).2 (hθ_int hθ_mem)
    rw [hfun, intervalIntegral.integral_add (h1.const_mul a)
      ((hintφ θ ⟨hθ_mem.1.le, hθ_mem.2⟩).const_mul a)]
    simp only [intervalIntegral.integral_const_mul]
    rw [h_inner_zero θ ⟨hθ_mem.1.le, hθ_mem.2⟩, mul_zero, add_zero]
  rw [h_congr]; simp only [intervalIntegral.integral_const_mul]
  rw [intervalIntegral_integral_swap hleθ hleφ hintθ']
  have h_outer_zero :
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (-Real.pi / 2)..(Real.pi / 2), dθ θ φ =
        ∫ φ in (0 : ℝ)..(2 * Real.pi), (0 : ℝ) := by
    refine intervalIntegral.integral_congr_ae ?_
    have h_ae_left := (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).1 hprod.prod_left_ae
    filter_upwards [h_ae_left] with φ hφ_int hφ_mem
    rw [Set.uIoc_of_le hleφ] at hφ_mem
    have h2 : IntervalIntegrable (fun θ ↦ dθ θ φ)
        MeasureTheory.volume (-Real.pi / 2) (Real.pi / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hleθ).2 (hφ_int hφ_mem)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun θ' ↦ (V θ' φ ⬝ᵥ unitTangentTheta θ' φ) * Real.cos θ')
      (f' := fun θ' ↦ dθ θ' φ)
      (fun θ' hθ' ↦ by
        rw [Set.uIcc_of_le hleθ] at hθ'
        exact ((hθ φ ⟨hφ_mem.1.le, hφ_mem.2⟩ θ' hθ').mul
          Real.differentiableAt_cos).hasDerivAt) h2
    rw [hftc, Real.cos_pi_div_two, neg_div, Real.cos_neg, Real.cos_pi_div_two]; ring
  rw [h_outer_zero, intervalIntegral.integral_zero, mul_zero]

/-- Spherical integration by parts: for a scalar field `f` and tangential vector field `V`
satisfying differentiability, `2π`-periodicity in longitude, and the corresponding integrability
hypotheses, `∫_{S_a} (∇_S f · V) dS = -∫_{S_a} f (∇_S · V) dS`. -/
theorem sphericalSurfaceIntegral_grad_dot_eq_neg {a : ℝ} {f : ℝ → ℝ → ℝ}
    {V : ℝ → ℝ → Fin 3 → ℝ}
    (hVtan : ∀ θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), IsTangential θ φ (V θ φ))
    (hfθ : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      DifferentiableAt ℝ (fun θ' ↦ f θ' φ) θ)
    (hfφ : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      DifferentiableAt ℝ (fun φ' ↦ f θ φ') φ)
    (hVθ : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      DifferentiableAt ℝ (fun θ' ↦ V θ' φ ⬝ᵥ unitTangentTheta θ' φ) θ)
    (hVφ : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      DifferentiableAt ℝ (fun φ' ↦ V θ φ' ⬝ᵥ unitTangentPhi φ') φ)
    (hfper : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), f θ (2 * Real.pi) = f θ 0)
    (hVper : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2), V θ (2 * Real.pi) = V θ 0)
    (hintθ : MeasureTheory.IntegrableOn
      (fun p : ℝ × ℝ ↦
        deriv (fun θ' ↦ ((f θ' p.2 • V θ' p.2) ⬝ᵥ
          unitTangentTheta θ' p.2) * Real.cos θ') p.1)
      (Set.Ioc (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioc (0 : ℝ) (2 * Real.pi))
      (MeasureTheory.volume.prod MeasureTheory.volume))
    (hintφ : ∀ θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2),
      IntervalIntegrable
        (fun φ' ↦ deriv (fun φ'' ↦ (f θ φ'' • V θ φ'') ⬝ᵥ unitTangentPhi φ'') φ')
        MeasureTheory.volume 0 (2 * Real.pi))
    (h1φ : ∀ θ ∈ Set.uIcc (-Real.pi / 2) (Real.pi / 2),
      IntervalIntegrable
        (fun φ ↦ (sphericalGrad a f θ φ ⬝ᵥ V θ φ) * (a ^ 2 * Real.cos θ))
        MeasureTheory.volume 0 (2 * Real.pi))
    (h2φ : ∀ θ ∈ Set.uIcc (-Real.pi / 2) (Real.pi / 2),
      IntervalIntegrable (fun φ ↦ (f θ φ * sphericalDiv a V θ φ) * (a ^ 2 * Real.cos θ))
        MeasureTheory.volume 0 (2 * Real.pi))
    (h1θ : IntervalIntegrable (fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (sphericalGrad a f θ φ ⬝ᵥ V θ φ) * (a ^ 2 * Real.cos θ))
      MeasureTheory.volume (-Real.pi / 2) (Real.pi / 2))
    (h2θ : IntervalIntegrable (fun θ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (f θ φ * sphericalDiv a V θ φ) * (a ^ 2 * Real.cos θ))
      MeasureTheory.volume (-Real.pi / 2) (Real.pi / 2)) :
    sphericalSurfaceIntegral a (fun θ φ ↦ sphericalGrad a f θ φ ⬝ᵥ V θ φ) =
      -sphericalSurfaceIntegral a (fun θ φ ↦ f θ φ * sphericalDiv a V θ φ) := by
  have hleθ : -Real.pi / 2 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hleφ : (0 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hdiv_zero : sphericalSurfaceIntegral a
      (sphericalDiv a (fun θ' φ' ↦ f θ' φ' • V θ' φ')) = 0 := by
    refine sphericalSurfaceIntegral_sphericalDiv_eq_zero ?_ ?_ ?_ hintθ hintφ
    · intro φ hφ_mem θ hθ_mem
      have h_eq : (fun θ' ↦ (f θ' φ • V θ' φ) ⬝ᵥ unitTangentTheta θ' φ) =
          fun θ' ↦ f θ' φ * (V θ' φ ⬝ᵥ unitTangentTheta θ' φ) := by
        ext θ'; simp [smul_dotProduct]
      rw [h_eq]; exact (hfθ φ hφ_mem θ hθ_mem).mul (hVθ φ hφ_mem θ hθ_mem)
    · intro θ hθ_mem φ hφ_mem
      have h_eq : (fun φ' ↦ (f θ φ' • V θ φ') ⬝ᵥ unitTangentPhi φ') =
          fun φ' ↦ f θ φ' * (V θ φ' ⬝ᵥ unitTangentPhi φ') := by
        ext φ'; simp [smul_dotProduct]
      rw [h_eq]; exact (hfφ θ hθ_mem φ hφ_mem).mul (hVφ θ hθ_mem φ hφ_mem)
    · intro θ hθ_mem; rw [hfper θ hθ_mem, hVper θ hθ_mem]
  have h_ae_ne : ∀ᵐ θ ∂MeasureTheory.volume, θ ≠ Real.pi / 2 := by
    rw [MeasureTheory.ae_iff]; simp
  have h_eq_sum :
      sphericalSurfaceIntegral a (sphericalDiv a (fun θ' φ' ↦ f θ' φ' • V θ' φ')) =
        sphericalSurfaceIntegral a (fun θ φ ↦
          sphericalGrad a f θ φ ⬝ᵥ V θ φ + f θ φ * sphericalDiv a V θ φ) := by
    rw [sphericalSurfaceIntegral_def, sphericalSurfaceIntegral_def]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [h_ae_ne] with θ hθ_ne hθ_mem
    rw [Set.uIoc_of_le hleθ] at hθ_mem
    have hθ_lt : θ < Real.pi / 2 := lt_of_le_of_ne hθ_mem.2 hθ_ne
    have hθ_oo : θ ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := ⟨hθ_mem.1, hθ_lt⟩
    have hθ_cc : θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := ⟨hθ_mem.1.le, hθ_mem.2⟩
    have hcos : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ_mem.1], hθ_lt⟩).ne'
    refine intervalIntegral.integral_congr fun φ hφ_mem ↦ ?_
    rw [Set.uIcc_of_le hleφ] at hφ_mem
    rw [sphericalDiv_mul hcos (hVtan θ hθ_oo φ hφ_mem) (hfθ φ hφ_mem θ hθ_cc)
      (hfφ θ hθ_cc φ hφ_mem) (hVθ φ hφ_mem θ hθ_cc) (hVφ θ hθ_cc φ hφ_mem)]
  rw [h_eq_sum, sphericalSurfaceIntegral_add h1φ h2φ h1θ h2θ] at hdiv_zero
  linarith

end Geometry.Sphere
