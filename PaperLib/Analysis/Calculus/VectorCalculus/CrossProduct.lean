module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.InnerProductSpace.Orientation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct
public import Mathlib.LinearAlgebra.CrossProduct
public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Normed.Operator.Bilinear
import TauCeti.Analysis.InnerProductSpace.Euclidean.CrossProduct

/-!
# The Three-Dimensional Euclidean Cross Product

This module defines the canonical bilinear cross product `EuclideanSpace.cross3` and its
continuous bilinear counterpart `EuclideanSpace.cross3CLM` on `EuclideanSpace ℝ (Fin 3)`,
bridging the coordinatewise `crossProduct` (`⨯₃`) from `Mathlib`, the skew-symmetric matrix
`TauCeti.crossProductMatrix`, and the Frenet–Serret cross product `InnerProductGeometry.cross3`.

## Main definitions

* `EuclideanSpace.cross3`: the ℝ-bilinear cross product on `EuclideanSpace ℝ (Fin 3)`.
* `EuclideanSpace.cross3CLM`: the continuous ℝ-bilinear cross product on
  `EuclideanSpace ℝ (Fin 3)`.

## Main results

* Bridges to `crossProduct`, `InnerProductGeometry.cross3`, and `TauCeti.crossProductMatrix`.
* Component and standard orthonormal basis formulas (`cross3_apply_zero`, `cross3_basisFun_*`).
* Antisymmetry, orthogonality, Binet–Cauchy, Lagrange's identity, norm bound, sine-of-angle
  formula, linear-independence criterion, BAC-CAB identities, Jacobi and Leibniz identities,
  and scalar triple product formulas (`Matrix.det` and orientation volume form).
* General matrix adjugate equivariance and `SO(3)` equivariance (`cross3_toEuclideanLin`,
  `cross3_toEuclideanLin_of_mem_specialOrthogonalGroup`).
* Analytic regularity and differentiation rules: bounded bilinearity, continuity, `C^n`
  smoothness, Fréchet product rule (`HasFDerivAt.cross3`, `fderiv_cross3_apply`), and curve
  derivative product rule (`HasDerivAt.cross3`, `deriv_cross3`).
* Non-vacuity and sharpness witnesses for the standard right-handed frame, non-commutativity,
  non-associativity, and unit operator norm.

All proofs use only standard Lean axioms.

## References

* Antonin Clerc, Michael Quellmalz, Moritz Piening, Philipp Flotho, Gregor Kornhardt, et al.,
  *HOT-POT: Optimal Transport for Sparse Stereo Matching*, arXiv:2601.12423 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix ContDiff

namespace EuclideanSpace

/-! ### Definition and bridges -/

/-- The canonical ℝ-bilinear cross product on `EuclideanSpace ℝ (Fin 3)`. -/
def cross3 :
    EuclideanSpace ℝ (Fin 3) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.mk₂ ℝ (fun u v ↦ WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp))
    (fun u₁ u₂ v ↦ by
      ext i
      change ((u₁.ofLp + u₂.ofLp) ⨯₃ v.ofLp) i = (u₁.ofLp ⨯₃ v.ofLp) i + (u₂.ofLp ⨯₃ v.ofLp) i
      simp [map_add])
    (fun c u v ↦ by
      ext i
      change ((c • u.ofLp) ⨯₃ v.ofLp) i = c * (u.ofLp ⨯₃ v.ofLp) i
      simp [map_smul])
    (fun u v₁ v₂ ↦ by
      ext i
      change (u.ofLp ⨯₃ (v₁.ofLp + v₂.ofLp)) i = (u.ofLp ⨯₃ v₁.ofLp) i + (u.ofLp ⨯₃ v₂.ofLp) i
      simp [map_add])
    (fun c u v ↦ by
      ext i
      change (u.ofLp ⨯₃ (c • v.ofLp)) i = c * (u.ofLp ⨯₃ v.ofLp) i
      simp [map_smul])

/-- Definitional formula for `EuclideanSpace.cross3` in terms of `crossProduct`. -/
theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by
  rfl

/-- Underlying tuple of the Euclidean cross product. -/
@[simp, grind =]
theorem ofLp_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    (cross3 u v).ofLp = u.ofLp ⨯₃ v.ofLp := by
  rfl

/-- Evaluating `EuclideanSpace.cross3` on `WithLp.toLp 2` vectors. -/
@[simp]
theorem cross3_toLp (a b : Fin 3 → ℝ) :
    cross3 (WithLp.toLp 2 a) (WithLp.toLp 2 b) = WithLp.toLp 2 (a ⨯₃ b) := by
  rfl

/-- Exact agreement between `EuclideanSpace.cross3` and `InnerProductGeometry.cross3`. -/
theorem cross3_eq_innerProductGeometry_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace.cross3 u v = InnerProductGeometry.cross3 u v := by
  rw [cross3_def, InnerProductGeometry.cross3_def]

/-- Exact bridge between `EuclideanSpace.cross3` and the skew-symmetric cross-product matrix. -/
theorem cross3_eq_toEuclideanLin_crossProductMatrix (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = (TauCeti.crossProductMatrix ℝ u.ofLp).toEuclideanLin v := by
  rw [cross3_def, Matrix.toLpLin_apply, TauCeti.crossProductMatrix_mulVec]

/-! ### Component and basis formulas -/

/-- Zeroth coordinate of the Euclidean cross product. -/
theorem cross3_apply_zero (u v : EuclideanSpace ℝ (Fin 3)) :
    (cross3 u v).ofLp 0 = u.ofLp 1 * v.ofLp 2 - u.ofLp 2 * v.ofLp 1 := by
  simp [cross_apply]

/-- First coordinate of the Euclidean cross product. -/
theorem cross3_apply_one (u v : EuclideanSpace ℝ (Fin 3)) :
    (cross3 u v).ofLp 1 = u.ofLp 2 * v.ofLp 0 - u.ofLp 0 * v.ofLp 2 := by
  simp [cross_apply]

/-- Second coordinate of the Euclidean cross product. -/
theorem cross3_apply_two (u v : EuclideanSpace ℝ (Fin 3)) :
    (cross3 u v).ofLp 2 = u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 := by
  simp [cross_apply]

/-- Standard basis product `e₀ × e₁ = e₂`. -/
theorem cross3_basisFun_zero_one :
    cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
      EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  ext i
  fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

/-- Standard basis product `e₁ × e₂ = e₀`. -/
theorem cross3_basisFun_one_two :
    cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
  ext i
  fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

/-- Standard basis product `e₂ × e₀ = e₁`. -/
theorem cross3_basisFun_two_zero :
    cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 2) (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
  ext i
  fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

/-- Single-coordinate cross product `single 0 a × single 1 b = single 2 (a * b)`. -/
theorem cross3_single_zero_one (a b : ℝ) :
    cross3 (EuclideanSpace.single (0 : Fin 3) a) (EuclideanSpace.single (1 : Fin 3) b) =
      EuclideanSpace.single (2 : Fin 3) (a * b) := by
  ext i
  fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

/-- Single-coordinate cross product `single 1 a × single 2 b = single 0 (a * b)`. -/
theorem cross3_single_one_two (a b : ℝ) :
    cross3 (EuclideanSpace.single (1 : Fin 3) a) (EuclideanSpace.single (2 : Fin 3) b) =
      EuclideanSpace.single (0 : Fin 3) (a * b) := by
  ext i
  fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

/-- Single-coordinate cross product `single 2 a × single 0 b = single 1 (a * b)`. -/
theorem cross3_single_two_zero (a b : ℝ) :
    cross3 (EuclideanSpace.single (2 : Fin 3) a) (EuclideanSpace.single (0 : Fin 3) b) =
      EuclideanSpace.single (1 : Fin 3) (a * b) := by
  ext i
  fin_cases i <;> simp [cross3_apply_zero, cross3_apply_one, cross3_apply_two]

/-! ### Algebraic and inner-product identities -/

private theorem inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- Antisymmetry of the Euclidean cross product. -/
theorem cross3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = -cross3 v u := by
  rw [cross3_eq_innerProductGeometry_cross3, cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.cross3_anticomm u v

/-- Additive form of antisymmetry of the Euclidean cross product. -/
theorem cross3_anticomm' (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v + cross3 v u = 0 := by
  rw [cross3_anticomm u v, neg_add_cancel]

/-- The cross product of any vector with itself vanishes. -/
@[simp, grind =]
theorem cross3_self (u : EuclideanSpace ℝ (Fin 3)) :
    cross3 u u = 0 := by
  rw [cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.cross3_self u

/-- Standard basis product `e₁ × e₀ = -e₂`. -/
theorem cross3_basisFun_one_zero :
    cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      -EuclideanSpace.basisFun (Fin 3) ℝ 2 := by
  rw [cross3_anticomm, cross3_basisFun_zero_one]

/-- Standard basis product `e₂ × e₁ = -e₀`. -/
theorem cross3_basisFun_two_one :
    cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 2) (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
      -EuclideanSpace.basisFun (Fin 3) ℝ 0 := by
  rw [cross3_anticomm, cross3_basisFun_one_two]

/-- Standard basis product `e₀ × e₂ = -e₁`. -/
theorem cross3_basisFun_zero_two :
    cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 2) =
      -EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
  rw [cross3_anticomm, cross3_basisFun_two_zero]

/-- The left factor is orthogonal to the cross product. -/
@[simp]
theorem inner_left_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 u v⟫_ℝ = 0 := by
  rw [cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.inner_self_cross3 u v

/-- The right factor is orthogonal to the cross product. -/
@[simp]
theorem inner_right_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 u v⟫_ℝ = 0 := by
  rw [cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.inner_cross3_self u v

/-- The cross product is orthogonal to its left factor. -/
@[simp]
theorem inner_cross3_left (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, u⟫_ℝ = 0 := by
  rw [cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.inner_cross3_left_self u v

/-- The cross product is orthogonal to its right factor. -/
@[simp]
theorem inner_cross3_right (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, v⟫_ℝ = 0 := by
  rw [cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.inner_cross3_right_self u v

/-- Binet–Cauchy identity for the inner product of two cross products. -/
theorem inner_cross3_cross3 (u v w z : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, cross3 w z⟫_ℝ = ⟪u, w⟫_ℝ * ⟪v, z⟫_ℝ - ⟪u, z⟫_ℝ * ⟪v, w⟫_ℝ := by
  rw [cross3_eq_innerProductGeometry_cross3, cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.inner_cross3_cross3 u v w z

/-- Lagrange's identity: `‖u × v‖² + ⟪u, v⟫² = ‖u‖² * ‖v‖²`. -/
theorem norm_cross3_sq_add_inner_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 + ⟪u, v⟫_ℝ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have h := inner_cross3_cross3 u v u v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm u v, ← sq] at h
  linarith

/-- Squared norm of the Euclidean cross product. -/
theorem norm_cross3_sq (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  linarith [norm_cross3_sq_add_inner_sq u v]

/-- Norm bound `‖u × v‖ ≤ ‖u‖ * ‖v‖`. -/
theorem norm_cross3_le (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖cross3 u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    rw [norm_cross3_sq, mul_pow]
    nlinarith [sq_nonneg ⟪u, v⟫_ℝ]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg v))).mp hsq

/-- Geometric norm formula `‖u × v‖ = ‖u‖ * ‖v‖ * sin(∠(u, v))`. -/
theorem norm_cross3_eq_mul_sin_angle (u v : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 u v‖ = ‖u‖ * ‖v‖ * Real.sin (InnerProductGeometry.angle u v) := by
  rw [cross3_def]
  exact InnerProductGeometry.norm_ofLp_crossProduct u v

/-- The cross product is nonzero if and only if the two vectors are linearly independent. -/
theorem cross3_ne_zero_iff_linearIndependent (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v ≠ 0 ↔ LinearIndependent ℝ ![u, v] := by
  have h1 : cross3 u v ≠ 0 ↔ u.ofLp ⨯₃ v.ofLp ≠ 0 := by
    rw [cross3_def]
    constructor
    · intro h h0
      apply h
      rw [h0]
      rfl
    · intro h h0
      apply h
      exact congrArg WithLp.ofLp h0
  rw [h1, crossProduct_ne_zero_iff_linearIndependent]
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hcomp : e.toLinearMap ∘ ![u, v] = ![u.ofLp, v.ofLp] := by
    ext i
    fin_cases i <;> rfl
  rw [← hcomp]
  exact LinearMap.linearIndependent_iff_of_injOn (f := e.toLinearMap) (v := ![u, v])
    (e.injective.injOn)

/-- The cross product vanishes if and only if the two vectors are linearly dependent. -/
theorem cross3_eq_zero_iff (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = 0 ↔ ¬ LinearIndependent ℝ ![u, v] := by
  rw [← cross3_ne_zero_iff_linearIndependent, not_not]

/-- Right-associated BAC-CAB vector triple product identity. -/
theorem cross3_cross3_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  simp_rw [cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.cross3_cross3_right u v w

/-- Left-associated BAC-CAB vector triple product identity. -/
theorem cross3_cross3_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (cross3 u v) w = ⟪u, w⟫_ℝ • v - ⟪v, w⟫_ℝ • u := by
  simp_rw [cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.cross3_cross3_left u v w

/-- The Jacobi identity for the three-dimensional Euclidean cross product. -/
theorem jacobi_cross3 (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) + cross3 v (cross3 w u) + cross3 w (cross3 u v) = 0 := by
  ext i
  change ((u.ofLp ⨯₃ (v.ofLp ⨯₃ w.ofLp)) + (v.ofLp ⨯₃ (w.ofLp ⨯₃ u.ofLp)) +
    (w.ofLp ⨯₃ (u.ofLp ⨯₃ v.ofLp))) i = 0
  rw [jacobi_cross]
  rfl

/-- The Leibniz derivation identity for the three-dimensional Euclidean cross product. -/
theorem leibniz_cross3 (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) = cross3 (cross3 u v) w + cross3 v (cross3 u w) := by
  ext i
  change (u.ofLp ⨯₃ (v.ofLp ⨯₃ w.ofLp)) i =
    ((u.ofLp ⨯₃ v.ofLp) ⨯₃ w.ofLp + v.ofLp ⨯₃ (u.ofLp ⨯₃ w.ofLp)) i
  rw [leibniz_cross]

/-- Scalar triple product expressed as a `3 × 3` determinant. -/
theorem inner_cross3_eq_det (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 v w⟫_ℝ = Matrix.det ![u.ofLp, v.ofLp, w.ofLp] := by
  rw [inner_eq_dotProduct, ofLp_cross3, triple_product_eq_det]

/-- Scalar triple product expressed via the standard Euclidean orientation volume form. -/
theorem inner_cross3_eq_volumeForm (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 v w⟫_ℝ =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation.volumeForm ![u, v, w] := by
  rw [inner_eq_dotProduct, ofLp_cross3, EuclideanSpace.volumeForm_basisFun_orientation_three]

/-- Cyclic invariance of the scalar triple product. -/
theorem inner_cross3_cyclic (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 v w⟫_ℝ = ⟪v, cross3 w u⟫_ℝ := by
  rw [inner_eq_dotProduct, inner_eq_dotProduct, ofLp_cross3, ofLp_cross3,
    triple_product_permutation]

/-- Moving the cross product from the right slot to the left slot of the inner product. -/
theorem inner_cross3_eq_inner_cross3_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 v w⟫_ℝ = ⟪cross3 u v, w⟫_ℝ := by
  rw [inner_cross3_cyclic, inner_cross3_cyclic, real_inner_comm]

/-! ### Continuous bilinear cross product -/

/-- The canonical continuous ℝ-bilinear cross product on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cross3CLM :
    EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  cross3.mkContinuous₂ 1 fun u v ↦ by
    simpa [one_mul] using norm_cross3_le u v

/-- Evaluation of `cross3CLM` agrees with `cross3`. -/
@[simp, grind =]
theorem cross3CLM_apply (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3CLM u v = cross3 u v :=
  LinearMap.mkContinuous₂_apply _ _ u v

/-- The bilinear operator norm of `cross3CLM` is at most `1`. -/
theorem norm_cross3CLM_le : ‖cross3CLM‖ ≤ 1 :=
  LinearMap.mkContinuous₂_norm_le _ zero_le_one _

/-- The bilinear operator norm of `cross3CLM` equals `1`. -/
theorem norm_cross3CLM : ‖cross3CLM‖ = 1 := by
  refine le_antisymm norm_cross3CLM_le ?_
  have h1 := ContinuousLinearMap.le_opNorm₂ cross3CLM
    (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)
  rw [cross3CLM_apply, cross3_basisFun_zero_one] at h1
  have hn0 : ‖EuclideanSpace.basisFun (Fin 3) ℝ 0‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0
  have hn1 : ‖EuclideanSpace.basisFun (Fin 3) ℝ 1‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 1
  have hn2 : ‖EuclideanSpace.basisFun (Fin 3) ℝ 2‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2
  rw [hn0, hn1, hn2, mul_one, mul_one] at h1
  exact h1

/-! ### Matrix and `SO(3)` equivariance -/

/-- Matrix equivariance of the Euclidean cross product via the transposed adjugate. -/
theorem cross3_toEuclideanLin (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (M.toEuclideanLin u) (M.toEuclideanLin v) =
      M.adjugateᵀ.toEuclideanLin (cross3 u v) := by
  simp [cross3_def, Matrix.toLpLin_apply, Matrix.mulVec_cross_mulVec]

/-- Special orthogonal equivariance of the Euclidean cross product under `Matrix.toEuclideanLin`. -/
theorem cross3_toEuclideanLin_of_mem_specialOrthogonalGroup {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (M.toEuclideanLin u) (M.toEuclideanLin v) = M.toEuclideanLin (cross3 u v) := by
  simp [cross3_def, Matrix.toLpLin_apply,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hM]

/-- Special orthogonal equivariance of the Euclidean cross product under
`Matrix.toEuclideanCLM`. -/
theorem cross3_toEuclideanCLM_of_mem_specialOrthogonalGroup {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (Matrix.toEuclideanCLM (𝕜 := ℝ) M u) (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) M (cross3 u v) := by
  simp only [Matrix.toEuclideanCLM_apply]
  exact cross3_toEuclideanLin_of_mem_specialOrthogonalGroup hM u v

/-! ### Continuity, smoothness, and differentiation -/

/-- The uncurried Euclidean cross product is a bounded ℝ-bilinear map. -/
theorem isBoundedBilinearMap_cross3 :
    IsBoundedBilinearMap ℝ
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ cross3 p.1 p.2) := by
  have h := cross3CLM.isBoundedBilinearMap
  simpa only [cross3CLM_apply] using h

/-- Joint continuity of the Euclidean cross product. -/
theorem continuous_cross3 :
    Continuous
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ cross3 p.1 p.2) :=
  isBoundedBilinearMap_cross3.continuous

/-- Joint `C^n` smoothness of the Euclidean cross product for any `n : WithTop ℕ∞`. -/
theorem contDiff_cross3 {n : WithTop ℕ∞} :
    ContDiff ℝ n
      (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦ cross3 p.1 p.2) :=
  isBoundedBilinearMap_cross3.contDiff

/-- Pointwise Fréchet derivative product rule for the Euclidean cross product. -/
theorem fderiv_cross3_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → EuclideanSpace ℝ (Fin 3)} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (h : E) :
    fderiv ℝ (fun y ↦ cross3 (u y) (v y)) x h =
      cross3 (fderiv ℝ u x h) (v x) + cross3 (u x) (fderiv ℝ v x h) := by
  have hf : HasFDerivAt (fun y ↦ cross3 (u y) (v y))
      ((cross3CLM.flip (v x)).comp (fderiv ℝ u x) +
        (cross3CLM (u x)).comp (fderiv ℝ v x)) x := by
    have h0 := cross3CLM.hasFDerivAt_of_bilinear hu.hasFDerivAt hv.hasFDerivAt
    have heq :
        cross3CLM.precompR E (u x) (fderiv ℝ v x) +
          cross3CLM.precompL E (fderiv ℝ u x) (v x) =
        (cross3CLM.flip (v x)).comp (fderiv ℝ u x) +
          (cross3CLM (u x)).comp (fderiv ℝ v x) := by
      ext y
      simp [add_comm]
    rw [heq] at h0
    simpa only [cross3CLM_apply] using h0
  rw [hf.fderiv]
  simp

/-- Derivative product rule for curves into `EuclideanSpace ℝ (Fin 3)`. -/
theorem deriv_cross3 {u v : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : DifferentiableAt ℝ u t) (hv : DifferentiableAt ℝ v t) :
    deriv (fun s ↦ cross3 (u s) (v s)) t =
      cross3 (deriv u t) (v t) + cross3 (u t) (deriv v t) := by
  simp_rw [cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.deriv_cross3 hu hv

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness: the standard right-handed basis frame satisfies `e₀ × e₁ = e₂`,
unit cross-product norm, and unit scalar triple product. -/
theorem cross3_basisFun_witness :
    cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1) =
        EuclideanSpace.basisFun (Fin 3) ℝ 2 ∧
      ‖cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)‖ = 1 ∧
      ⟪EuclideanSpace.basisFun (Fin 3) ℝ 0,
        cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 2)⟫_ℝ =
        1 := by
  refine ⟨cross3_basisFun_zero_one, ?_, ?_⟩
  · rw [cross3_basisFun_zero_one]
    exact (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 2
  · rw [cross3_basisFun_one_two, real_inner_self_eq_norm_sq,
      (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 0, one_pow]

/-- Non-commutativity witness: `e₀ × e₁ ≠ e₁ × e₀`. -/
theorem cross3_not_comm :
    cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1) ≠
      cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 1) (EuclideanSpace.basisFun (Fin 3) ℝ 0) := by
  rw [cross3_basisFun_zero_one, cross3_basisFun_one_zero]
  intro h
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 2) h
  norm_num [EuclideanSpace.basisFun_apply] at h2

/-- Non-associativity witness: `(e₀ × e₀) × e₁ ≠ e₀ × (e₀ × e₁)`. -/
theorem cross3_not_assoc :
    cross3 (cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 0))
        (EuclideanSpace.basisFun (Fin 3) ℝ 1) ≠
      cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 0)
        (cross3 (EuclideanSpace.basisFun (Fin 3) ℝ 0) (EuclideanSpace.basisFun (Fin 3) ℝ 1)) := by
  rw [cross3_self, map_zero, LinearMap.zero_apply, cross3_basisFun_zero_one,
    cross3_basisFun_zero_two]
  intro h
  have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp 1) h
  norm_num [EuclideanSpace.basisFun_apply] at h1

end EuclideanSpace

/-! ### Dot-notation calculus and continuity API -/

namespace Continuous

/-- The pointwise cross product of two continuous maps is continuous. -/
theorem cross3 {X : Type*} [TopologicalSpace X] {u v : X → EuclideanSpace ℝ (Fin 3)}
    (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun x ↦ EuclideanSpace.cross3 (u x) (v x)) :=
  EuclideanSpace.continuous_cross3.comp (hu.prodMk hv)

end Continuous

namespace ContinuousAt

/-- The pointwise cross product of two maps continuous at `x` is continuous at `x`. -/
theorem cross3 {X : Type*} [TopologicalSpace X] {u v : X → EuclideanSpace ℝ (Fin 3)} {x : X}
    (hu : ContinuousAt u x) (hv : ContinuousAt v x) :
    ContinuousAt (fun y ↦ EuclideanSpace.cross3 (u y) (v y)) x :=
  EuclideanSpace.continuous_cross3.continuousAt.comp (hu.prodMk hv)

end ContinuousAt

namespace ContDiff

/-- The pointwise cross product of two `C^n` maps is `C^n`. -/
theorem cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {u v : E → EuclideanSpace ℝ (Fin 3)} (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun x ↦ EuclideanSpace.cross3 (u x) (v x)) :=
  EuclideanSpace.contDiff_cross3.comp (hu.prodMk hv)

end ContDiff

namespace ContDiffAt

/-- The pointwise cross product of two maps `C^n` at `x` is `C^n` at `x`. -/
theorem cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : WithTop ℕ∞}
    {u v : E → EuclideanSpace ℝ (Fin 3)} {x : E}
    (hu : ContDiffAt ℝ n u x) (hv : ContDiffAt ℝ n v x) :
    ContDiffAt ℝ n (fun y ↦ EuclideanSpace.cross3 (u y) (v y)) x :=
  EuclideanSpace.contDiff_cross3.contDiffAt.comp x (hu.prodMk hv)

end ContDiffAt

namespace HasFDerivAt

/-- Fréchet derivative product rule for the Euclidean cross product. -/
theorem cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → EuclideanSpace ℝ (Fin 3)} {u' v' : E →L[ℝ] EuclideanSpace ℝ (Fin 3)} {x : E}
    (hu : HasFDerivAt u u' x) (hv : HasFDerivAt v v' x) :
    HasFDerivAt (fun y ↦ EuclideanSpace.cross3 (u y) (v y))
      ((EuclideanSpace.cross3CLM.flip (v x)).comp u' +
        (EuclideanSpace.cross3CLM (u x)).comp v') x := by
  have h0 := EuclideanSpace.cross3CLM.hasFDerivAt_of_bilinear hu hv
  have heq :
      EuclideanSpace.cross3CLM.precompR E (u x) v' +
        EuclideanSpace.cross3CLM.precompL E u' (v x) =
      (EuclideanSpace.cross3CLM.flip (v x)).comp u' +
        (EuclideanSpace.cross3CLM (u x)).comp v' := by
    ext y
    simp [add_comm]
  rw [heq] at h0
  simpa only [EuclideanSpace.cross3CLM_apply] using h0

end HasFDerivAt

namespace DifferentiableAt

/-- The pointwise cross product of two maps differentiable at `x` is differentiable at `x`. -/
theorem cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → EuclideanSpace ℝ (Fin 3)} {x : E}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    DifferentiableAt ℝ (fun y ↦ EuclideanSpace.cross3 (u y) (v y)) x :=
  (hu.hasFDerivAt.cross3 hv.hasFDerivAt).differentiableAt

end DifferentiableAt

namespace Differentiable

/-- The pointwise cross product of two differentiable maps is differentiable. -/
theorem cross3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u v : E → EuclideanSpace ℝ (Fin 3)}
    (hu : Differentiable ℝ u) (hv : Differentiable ℝ v) :
    Differentiable ℝ (fun y ↦ EuclideanSpace.cross3 (u y) (v y)) :=
  fun x ↦ (hu x).cross3 (hv x)

end Differentiable

namespace HasDerivAt

/-- Curve derivative product rule for the Euclidean cross product. -/
theorem cross3 {u v : ℝ → EuclideanSpace ℝ (Fin 3)} {u' v' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ EuclideanSpace.cross3 (u s) (v s))
      (EuclideanSpace.cross3 u' (v t) + EuclideanSpace.cross3 (u t) v') t := by
  simp_rw [EuclideanSpace.cross3_eq_innerProductGeometry_cross3]
  exact InnerProductGeometry.hasDerivAt_cross3 hu hv

end HasDerivAt
