module

public import PaperLib.Geometry.Finsler.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lagrange Geometry of Least-Squares Variational Systems

Tangent-space coordinate partial derivatives, fundamental metric matrices, canonical Euclidean
semisprays, nonlinear connections, adapted Berwald--Cartan horizontal derivatives, Cartan
d-torsion tensors, Lagrangian Yang--Mills electromagnetic-like energies, and the complete
variational and geometric theory of the least-squares Lagrangian `L(x, y) = ‖y - X(x)‖²`
associated to a first-order autonomous vector field `X : ℝⁿ → ℝⁿ`.

## Main declarations

- **Tangent-space calculus & semisprays**: `posPartial`, `velPartial`, `mixedPartial`,
  `lagrangianMetricMatrix`, `lagrangianSemispray`.
- **Connections, horizontal calculus, Cartan d-torsions & Yang--Mills energy**:
  `lagrangianNonlinearConn`, `horizDeriv`, `horizDeriv_eq_posPartial`, `lagrangianDTorsion`,
  `lagrangianDTorsion_swap`, `lagrangianDTorsion_self`, `electromagneticMatrix`,
  `yangMillsEnergy`, `yangMillsEnergy_eq_sum_sq`, `yangMillsEnergy_nonneg`,
  `yangMillsEnergy_eq_zero_iff`, `half_trace_neg_mul_transpose_fin_three`.
- **Least-squares Lagrangian & variational global minimum**: `leastSquaresLagrangian`,
  `leastSquaresLagrangian_eq_sum_sq`, `leastSquaresLagrangian_nonneg`,
  `leastSquaresLagrangian_eq_zero_iff`, `contDiff_leastSquaresLagrangian_vel`,
  `contDiff_leastSquaresLagrangian`, `lagrangianAction_leastSquaresLagrangian_nonneg`,
  `lagrangianAction_leastSquaresLagrangian_eq_zero_iff`.
- **Partials, semispray & Euler--Lagrange equivalence**:
  `velPartial_leastSquaresLagrangian`, `partialDeriv_velPartial_leastSquaresLagrangian`,
  `lagrangianMetricMatrix_leastSquaresLagrangian`, `posPartial_leastSquaresLagrangian`,
  `mixedPartial_leastSquaresLagrangian`, `lagrangianSemispray_leastSquaresLagrangian`,
  `eulerLagrange_leastSquaresLagrangian_eq_semispray`,
  `eulerLagrange_coord_iff_semispray_leastSquaresLagrangian`,
  `hasDerivAt_fderiv_leastSquaresLagrangian_iff_coord`,
  `hasDerivAt_fderiv_leastSquaresLagrangian_iff_semispray`,
  `isActionStationary_leastSquaresLagrangian_iff_semispray`,
  `semispray_ode_leastSquaresLagrangian_of_hasDerivAt`,
  `isActionStationary_leastSquaresLagrangian_of_hasDerivAt`.
- **Canonical nonlinear connection, Cartan d-torsions & Yang--Mills characterization**:
  `lagrangianNonlinearConn_leastSquaresLagrangian`,
  `transpose_lagrangianNonlinearConn_leastSquaresLagrangian`,
  `lagrangianNonlinearConn_leastSquaresLagrangian_swap`,
  `lagrangianNonlinearConn_leastSquaresLagrangian_self`,
  `lagrangianNonlinearConn_leastSquaresLagrangian_eq_zero_iff`,
  `lagrangianDTorsion_leastSquaresLagrangian`,
  `lagrangianDTorsion_leastSquaresLagrangian_eq_neg_partialDeriv`,
  `lagrangianDTorsion_leastSquaresLagrangian_eq_partialDeriv`,
  `yangMillsEnergy_leastSquaresLagrangian_eq_zero_iff`.
- **Witnesses**: `planarRotationField`, `planarCircleCurve`, `planarRadialField`.

## References

- R. Miron and M. Anastasiei, *The Geometry of Lagrange Spaces: Theory and Applications*,
  Springer Netherlands, 1994, DOI: `10.1007/978-94-011-0788-4`.
- R. Miron, D. Hrimiuc, H. Shimada, and S. V. Sabău, *The Geometry of Hamilton and Lagrange
  Spaces*, Springer Netherlands, 2002, DOI: `10.1007/0-306-47135-3`.
- C. Udrişte, *Geometric Dynamics*, Springer Netherlands, 2000, DOI: `10.1007/978-94-011-4187-1`.
- M. Crampin, *Tangent bundle geometry Lagrangian dynamics*, J. Phys. A: Math. Gen. 16 (1983),
  no. 16, 3755–3772, DOI: `10.1088/0305-4470/16/16/014`.
* Ana-Maria Boldeanu, Mircea Neagu, *Lagrange-Hamilton geometry applied to a Lotka-Volterra
  dynamical system*, arXiv:2510.09843 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Matrix
open scoped ContDiff Interval Topology

namespace PaperLib.LagrangeHamilton

/-! ### 1. Tangent-Space Partial Derivatives and Canonical Semispray -/

section TangentPartials

variable {n : ℕ}

/-- Coordinate partial derivative `∂f/∂x^k` of a tangent-space function
`f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ` at `(x, y)`. -/
noncomputable def posPartial
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) : ℝ :=
  FinslerGeometry.partialDeriv (fun z ↦ f (z, y)) x k

/-- Definitional formula for `PaperLib.LagrangeHamilton.posPartial`. -/
theorem posPartial_def (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    posPartial f x y = fun k ↦ FinslerGeometry.partialDeriv (fun z ↦ f (z, y)) x k := by rfl

/-- Evaluation of `PaperLib.LagrangeHamilton.posPartial`. -/
@[grind =]
theorem posPartial_apply (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    posPartial f x y k = FinslerGeometry.partialDeriv (fun z ↦ f (z, y)) x k := by rfl

/-- Coordinate partial derivative `∂f/∂y^k` of a tangent-space function
`f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ` at `(x, y)`. -/
noncomputable def velPartial
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) : ℝ :=
  FinslerGeometry.partialDeriv (fun v ↦ f (x, v)) y k

/-- Definitional formula for `PaperLib.LagrangeHamilton.velPartial`. -/
theorem velPartial_def (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    velPartial f x y = fun k ↦ FinslerGeometry.partialDeriv (fun v ↦ f (x, v)) y k := by rfl

/-- Evaluation of `PaperLib.LagrangeHamilton.velPartial`. -/
@[grind =]
theorem velPartial_apply (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    velPartial f x y k = FinslerGeometry.partialDeriv (fun v ↦ f (x, v)) y k := by rfl

/-- Mixed partial derivative `∂²f/(∂x^j ∂y^k) = ∂(∂f/∂y^k)/∂x^j` of a tangent-space function
`f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ` at `(x, y)`. -/
noncomputable def mixedPartial
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (j k : Fin n) : ℝ :=
  FinslerGeometry.partialDeriv (fun z ↦ velPartial f z y k) x j

/-- Definitional formula for `PaperLib.LagrangeHamilton.mixedPartial`. -/
theorem mixedPartial_def (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    mixedPartial f x y j =
      fun k ↦ FinslerGeometry.partialDeriv (fun z ↦ velPartial f z y k) x j := by rfl

/-- Evaluation of `PaperLib.LagrangeHamilton.mixedPartial`. -/
@[grind =]
theorem mixedPartial_apply (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    mixedPartial f x y j k = FinslerGeometry.partialDeriv (fun z ↦ velPartial f z y k) x j := by rfl

/-- Fundamental Lagrangian metric matrix `g_{ij}(x, y) = (1 / 2) ∂²L / (∂y^i ∂y^j)`. -/
noncomputable def lagrangianMetricMatrix
    (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (1 / 2 : ℝ) * FinslerGeometry.partialDeriv (fun v ↦ velPartial L x v j) y i

/-- Definitional formula for `PaperLib.LagrangeHamilton.lagrangianMetricMatrix`. -/
theorem lagrangianMetricMatrix_def (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    lagrangianMetricMatrix L x y = Matrix.of fun i j ↦
      (1 / 2 : ℝ) * FinslerGeometry.partialDeriv (fun v ↦ velPartial L x v j) y i := by rfl

/-- Entrywise evaluation of `PaperLib.LagrangeHamilton.lagrangianMetricMatrix`. -/
@[grind =]
theorem lagrangianMetricMatrix_apply (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    lagrangianMetricMatrix L x y i j =
      (1 / 2 : ℝ) * FinslerGeometry.partialDeriv (fun v ↦ velPartial L x v j) y i := by rfl

/-- Canonical semispray `G^k(x, y) = (1 / 4) (∑_j (∂²L / ∂x^j ∂y^k) y^j - ∂L / ∂x^k)` associated
to a Lagrangian `L` with unit Euclidean fundamental metric tensor `g_{ij} = δ_{ij}`. -/
noncomputable def lagrangianSemispray
    (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k ↦
    (1 / 4 : ℝ) * (∑ j : Fin n, mixedPartial L x y j k * y j - posPartial L x y k)

/-- Definitional formula for `PaperLib.LagrangeHamilton.lagrangianSemispray`. -/
theorem lagrangianSemispray_def (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    lagrangianSemispray L x y = WithLp.toLp 2 fun k ↦
      (1 / 4 : ℝ) * (∑ j : Fin n, mixedPartial L x y j k * y j - posPartial L x y k) := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.lagrangianSemispray`. -/
@[grind =]
theorem lagrangianSemispray_apply (L : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    lagrangianSemispray L x y k =
      (1 / 4 : ℝ) * (∑ j : Fin n, mixedPartial L x y j k * y j - posPartial L x y k) := by rfl

/-- If `v ↦ f (x, v)` is constant at fixed `x`, its velocity partial derivatives vanish. -/
theorem velPartial_eq_zero_of_const_vel
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : ∀ v, f (x, v) = f (x, y)) (k : Fin n) :
    velPartial f x y k = 0 := by
  have hfun : (fun v ↦ f (x, v)) = fun _ ↦ f (x, y) := funext hf
  simp [velPartial_apply, hfun]

end TangentPartials

/-! ### 2. Nonlinear Connection, Horizontal Derivative, Cartan d-Torsions, and Yang--Mills Energy -/

section ConnectionAndTorsion

variable {n : ℕ}

/-- Canonical nonlinear connection `N^i_j(x, y) = ∂G^i / ∂y^j` generated by a semispray `G`. -/
noncomputable def lagrangianNonlinearConn
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ FinslerGeometry.partialDeriv (fun v ↦ G x v i) y j

/-- Definitional formula for `PaperLib.LagrangeHamilton.lagrangianNonlinearConn`. -/
theorem lagrangianNonlinearConn_def
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    lagrangianNonlinearConn G x y =
      Matrix.of fun i j ↦ FinslerGeometry.partialDeriv (fun v ↦ G x v i) y j := by rfl

/-- Entrywise evaluation of `PaperLib.LagrangeHamilton.lagrangianNonlinearConn`. -/
@[grind =]
theorem lagrangianNonlinearConn_apply
    (G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    lagrangianNonlinearConn G x y i j = FinslerGeometry.partialDeriv (fun v ↦ G x v i) y j := by rfl

/-- Adapted horizontal derivative `δf / δx^k = ∂f / ∂x^k - ∑_r N^r_k (∂f / ∂y^r)` associated to a
nonlinear connection `N`. -/
noncomputable def horizDeriv
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) : ℝ :=
  posPartial f x y k - ∑ r : Fin n, N x y r k * velPartial f x y r

/-- Definitional formula for `PaperLib.LagrangeHamilton.horizDeriv`. -/
theorem horizDeriv_def
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    horizDeriv N f x y =
      fun k ↦ posPartial f x y k - ∑ r : Fin n, N x y r k * velPartial f x y r := by rfl

/-- Evaluation of `PaperLib.LagrangeHamilton.horizDeriv`. -/
@[grind =]
theorem horizDeriv_apply
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    horizDeriv N f x y k = posPartial f x y k - ∑ r : Fin n, N x y r k * velPartial f x y r := by
  rfl

/-- When `v ↦ f (x, v)` is constant at `x`, the adapted horizontal derivative `horizDeriv N f x y k`
coincides with the coordinate partial derivative `posPartial f x y k`. -/
theorem horizDeriv_eq_posPartial_of_const_vel
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {x y : EuclideanSpace ℝ (Fin n)} (hf : ∀ v, f (x, v) = f (x, y)) (k : Fin n) :
    horizDeriv N f x y k = posPartial f x y k := by
  rw [horizDeriv_apply]
  simp only [velPartial_eq_zero_of_const_vel hf, mul_zero, Finset.sum_const_zero, sub_zero]

/-- For a velocity-independent function `f` (`∀ x y₁ y₂, f (x, y₁) = f (x, y₂)`), the adapted
horizontal derivative `horizDeriv N f` simplifies to `posPartial f`. -/
theorem horizDeriv_eq_posPartial
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ x y₁ y₂, f (x, y₁) = f (x, y₂))
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    horizDeriv N f x y k = posPartial f x y k :=
  horizDeriv_eq_posPartial_of_const_vel N (fun v ↦ hf x v y) k

/-- Cartan d-torsion tensor `R^i_{jk} = δN^i_j / δx^k - δN^i_k / δx^j` of a nonlinear connection
`N` when the adapted horizontal/vertical linear connection components vanish. -/
noncomputable def lagrangianDTorsion
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) : ℝ :=
  horizDeriv N (fun p ↦ N p.1 p.2 i j) x y k - horizDeriv N (fun p ↦ N p.1 p.2 i k) x y j

/-- Definitional formula for `PaperLib.LagrangeHamilton.lagrangianDTorsion`. -/
theorem lagrangianDTorsion_def
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    lagrangianDTorsion N x y i j = fun k ↦
      horizDeriv N (fun p ↦ N p.1 p.2 i j) x y k - horizDeriv N (fun p ↦ N p.1 p.2 i k) x y j := by
  rfl

/-- Evaluation of `PaperLib.LagrangeHamilton.lagrangianDTorsion`. -/
@[grind =]
theorem lagrangianDTorsion_apply
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    lagrangianDTorsion N x y i j k =
      horizDeriv N (fun p ↦ N p.1 p.2 i j) x y k - horizDeriv N (fun p ↦ N p.1 p.2 i k) x y j := by
  rfl

/-- Skew-symmetry of the Cartan d-torsion `lagrangianDTorsion N x y i j k` in `(j, k)`. -/
theorem lagrangianDTorsion_swap
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    lagrangianDTorsion N x y i k j = -lagrangianDTorsion N x y i j k := by
  simp only [lagrangianDTorsion_apply]
  ring

/-- Diagonal vanishing `lagrangianDTorsion N x y i k k = 0` in the lower indices. -/
theorem lagrangianDTorsion_self
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i k : Fin n) :
    lagrangianDTorsion N x y i k k = 0 := by
  simp only [lagrangianDTorsion_apply, sub_self]

/-- Electromagnetic-like matrix `F(x, y) = -N(x, y)` associated to a nonlinear connection `N` on a
unit Euclidean Lagrangian background. -/
def electromagneticMatrix
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  -N x y

/-- Definitional formula for `PaperLib.LagrangeHamilton.electromagneticMatrix`. -/
theorem electromagneticMatrix_def
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    electromagneticMatrix N x y = -N x y := by rfl

/-- Entrywise evaluation of `PaperLib.LagrangeHamilton.electromagneticMatrix`. -/
@[grind =]
theorem electromagneticMatrix_apply
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    electromagneticMatrix N x y i j = -N x y i j := by rfl

/-- Lagrangian Yang--Mills electromagnetic-like energy `(1 / 2) * tr(F * Fᵀ)` associated to `N`. -/
noncomputable def yangMillsEnergy
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * Matrix.trace (electromagneticMatrix N x y * (electromagneticMatrix N x y)ᵀ)

/-- Definitional formula for `PaperLib.LagrangeHamilton.yangMillsEnergy`. -/
theorem yangMillsEnergy_def
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    yangMillsEnergy N = fun x y ↦ (1 / 2 : ℝ) *
      Matrix.trace (electromagneticMatrix N x y * (electromagneticMatrix N x y)ᵀ) := by rfl

/-- Evaluation of `PaperLib.LagrangeHamilton.yangMillsEnergy`. -/
@[grind =]
theorem yangMillsEnergy_apply
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    yangMillsEnergy N x y = (1 / 2 : ℝ) *
      Matrix.trace (electromagneticMatrix N x y * (electromagneticMatrix N x y)ᵀ) := by rfl

/-- Entrywise sum-of-squares formula `(1 / 2) * ∑ i, ∑ j, (N x y i j) ^ 2` for `yangMillsEnergy`. -/
theorem yangMillsEnergy_eq_sum_sq
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    yangMillsEnergy N x y = (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, (N x y i j) ^ 2 := by
  rw [yangMillsEnergy_apply, Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, transpose_apply, electromagneticMatrix_apply,
    neg_mul_neg, sq]

/-- Nonnegativity of the Lagrangian Yang--Mills electromagnetic-like energy. -/
theorem yangMillsEnergy_nonneg
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ yangMillsEnergy N x y := by
  rw [yangMillsEnergy_eq_sum_sq]
  positivity

/-- The Lagrangian Yang--Mills energy vanishes at `(x, y)` if and only if `N x y = 0`. -/
theorem yangMillsEnergy_eq_zero_iff
    (N : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    yangMillsEnergy N x y = 0 ↔ N x y = 0 := by
  rw [yangMillsEnergy_eq_sum_sq]
  have hhalf : (1 / 2 : ℝ) ≠ 0 := by norm_num
  rw [mul_eq_zero, or_iff_right hhalf]
  constructor
  · intro hsum
    ext i j
    have hi : ∑ k : Fin n, (N x y i k) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp
        hsum i (Finset.mem_univ i)
    have hij : (N x y i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hij
  · intro h0
    simp [h0]

/-- For a `3 × 3` skew-symmetric real matrix `M` (`Mᵀ = -M`), half the Frobenius norm squared of
`-M` equals `(M 0 1) ^ 2 + (M 0 2) ^ 2 + (M 1 2) ^ 2`. -/
theorem half_trace_neg_mul_transpose_fin_three {M : Matrix (Fin 3) (Fin 3) ℝ} (hM : Mᵀ = -M) :
    (1 / 2 : ℝ) * Matrix.trace ((-M) * (-M)ᵀ) = (M 0 1) ^ 2 + (M 0 2) ^ 2 + (M 1 2) ^ 2 := by
  have hentry : ∀ i j : Fin 3, M j i = -M i j := fun i j ↦ by
    have h := congrFun (congrFun hM i) j
    rwa [Matrix.transpose_apply, Matrix.neg_apply] at h
  have h00 : M 0 0 = 0 := by linarith [hentry 0 0]
  have h11 : M 1 1 = 0 := by linarith [hentry 1 1]
  have h22 : M 2 2 = 0 := by linarith [hentry 2 2]
  have h10 : M 1 0 = -M 0 1 := hentry 0 1
  have h20 : M 2 0 = -M 0 2 := hentry 0 2
  have h21 : M 2 1 = -M 1 2 := hentry 1 2
  rw [Matrix.trace, Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.mul_apply, transpose_apply, Matrix.neg_apply,
    Fin.sum_univ_three, h00, h11, h22, h10, h20, h21]
  ring

/-- In dimension `3`, when `N x y` is skew-symmetric, `yangMillsEnergy N x y` equals the sum of
squares of its three strict upper-triangular entries. -/
theorem yangMillsEnergy_fin_three_of_skew
    {N : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {x y : EuclideanSpace ℝ (Fin 3)} (hN : (N x y)ᵀ = -N x y) :
    yangMillsEnergy N x y = (N x y 0 1) ^ 2 + (N x y 0 2) ^ 2 + (N x y 1 2) ^ 2 := by
  rw [yangMillsEnergy_apply, electromagneticMatrix_def]
  exact half_trace_neg_mul_transpose_fin_three hN

end ConnectionAndTorsion

/-! ### 3. Least-Squares Lagrangian, Action Global Minimum, Semispray, and Cartan Geometry -/

section LeastSquaresLagrangian

variable {n : ℕ}

private abbrev coordCLM (i : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i

private theorem single_coord (k i : Fin n) :
    (EuclideanSpace.single k (1 : ℝ)) i = if i = k then 1 else 0 := by
  simp [EuclideanSpace.single]

private theorem euclideanSpace_clm_ext {φ ψ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    (h : ∀ k : Fin n, φ (EuclideanSpace.single k 1) = ψ (EuclideanSpace.single k 1)) : φ = ψ := by
  ext v
  have hv : v = ∑ k : Fin n, v k • EuclideanSpace.single k (1 : ℝ) := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  rw [hv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, map_smul, h k]

/-- The least-squares Lagrangian `L(x, y) = ‖y - X(x)‖²` associated to a vector field `X` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def leastSquaresLagrangian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖p.2 - X p.1‖ ^ 2

/-- Definitional formula for `PaperLib.LagrangeHamilton.leastSquaresLagrangian`. -/
theorem leastSquaresLagrangian_def (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    leastSquaresLagrangian X = fun p ↦ ‖p.2 - X p.1‖ ^ 2 := by rfl

/-- Evaluation of `PaperLib.LagrangeHamilton.leastSquaresLagrangian`. -/
@[grind =]
theorem leastSquaresLagrangian_apply (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    leastSquaresLagrangian X p = ‖p.2 - X p.1‖ ^ 2 := by rfl

/-- Coordinate sum-of-squares expansion `∑ i, (y i - X x i) ^ 2` of `leastSquaresLagrangian`. -/
theorem leastSquaresLagrangian_eq_sum_sq (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    leastSquaresLagrangian X (x, y) = ∑ i : Fin n, (y i - X x i) ^ 2 := by
  rw [leastSquaresLagrangian_apply, EuclideanSpace.real_norm_sq_eq]
  simp

/-- The least-squares Lagrangian is everywhere nonnegative. -/
theorem leastSquaresLagrangian_nonneg (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    0 ≤ leastSquaresLagrangian X p := by
  rw [leastSquaresLagrangian_apply]
  positivity

/-- The least-squares Lagrangian vanishes at `(x, y)` if and only if `y = X x`. -/
theorem leastSquaresLagrangian_eq_zero_iff
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    leastSquaresLagrangian X (x, y) = 0 ↔ y = X x := by
  simp [leastSquaresLagrangian_apply, sub_eq_zero]

private theorem leastSquaresLagrangian_eq_proj_sum
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    leastSquaresLagrangian X = fun p ↦
      ∑ i : Fin n, (coordCLM i p.2 - coordCLM i (X p.1)) ^ 2 := by
  ext ⟨x, y⟩
  exact leastSquaresLagrangian_eq_sum_sq X x y

/-- Unconditional fiberwise `C^∞` smoothness of `y ↦ leastSquaresLagrangian X (x, y)` at fixed base
point `x`, requiring no regularity hypothesis on `X`. -/
theorem contDiff_leastSquaresLagrangian_vel
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ ∞ (fun y ↦ leastSquaresLagrangian X (x, y)) := by
  have hfun : (fun y ↦ leastSquaresLagrangian X (x, y)) =
      fun y ↦ ∑ i : Fin n, (coordCLM i y - X x i) ^ 2 := by
    ext y
    exact leastSquaresLagrangian_eq_sum_sq X x y
  rw [hfun]
  exact ContDiff.sum fun i _ ↦ ((coordCLM i).contDiff.sub contDiff_const).pow 2

/-- Pointwise `C^m` smoothness of `leastSquaresLagrangian X` at `p` from `C^m` smoothness of `X`
at `p.1`. -/
theorem contDiffAt_leastSquaresLagrangian {m : WithTop ℕ∞}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ m X p.1) :
    ContDiffAt ℝ m (leastSquaresLagrangian X) p := by
  rw [leastSquaresLagrangian_eq_proj_sum]
  refine ContDiffAt.sum fun i _ ↦ ?_
  have h1 : ContDiffAt ℝ m (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      coordCLM i q.2) p :=
    (coordCLM i).contDiff.contDiffAt.comp p contDiffAt_snd
  have h2 : ContDiffAt ℝ m (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      coordCLM i (X q.1)) p :=
    (coordCLM i).contDiff.contDiffAt.comp p (hX.comp p contDiffAt_fst)
  exact (h1.sub h2).pow 2

/-- Global `C^m` smoothness of `leastSquaresLagrangian X` from `ContDiff ℝ m X`. -/
theorem contDiff_leastSquaresLagrangian {m : WithTop ℕ∞}
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hX : ContDiff ℝ m X) :
    ContDiff ℝ m (leastSquaresLagrangian X) :=
  contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_leastSquaresLagrangian hX.contDiffAt

/-- Nonnegativity of `TauCeti.lagrangianAction` for `leastSquaresLagrangian X` on `[a, b]` when
`a ≤ b`. -/
theorem lagrangianAction_leastSquaresLagrangian_nonneg
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (q : ℝ → EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a ≤ b) :
    0 ≤ TauCeti.lagrangianAction (fun _ ↦ leastSquaresLagrangian X) q a b := by
  rw [TauCeti.lagrangianAction_def]
  exact intervalIntegral.integral_nonneg hab fun _ _ ↦ leastSquaresLagrangian_nonneg X _

/-- **Variational Global Minimum Principle.** For `a < b`, a continuous vector field `X`, and a
curve `q` that is `C¹` on `[a, b]`, the action `TauCeti.lagrangianAction` of
`leastSquaresLagrangian X` vanishes if and only if `q` solves `deriv q t = X (q t)` on `[a, b]`. -/
theorem lagrangianAction_leastSquaresLagrangian_eq_zero_iff
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hab : a < b)
    (hX : Continuous X) (hq : ∀ t ∈ Set.Icc a b, ContDiffAt ℝ 1 q t) :
    TauCeti.lagrangianAction (fun _ ↦ leastSquaresLagrangian X) q a b = 0 ↔
      ∀ t ∈ Set.Icc a b, deriv q t = X (q t) := by
  rw [TauCeti.lagrangianAction_def]
  let g : ℝ → ℝ := fun t ↦ leastSquaresLagrangian X (q t, deriv q t)
  have hg_cont : ContinuousOn g (Set.Icc a b) := by
    intro t ht
    have hqt : ContinuousAt q t := (hq t ht).continuousAt
    have hdqt : ContinuousAt (deriv q) t :=
      ((hq t ht).derivWithin (m := 0) (by norm_num)).continuousAt
    have hnorm : ContinuousAt (fun s ↦ ‖deriv q s - X (q s)‖ ^ 2) t :=
      ((hdqt.sub (hX.continuousAt.comp hqt)).norm).pow 2
    exact hnorm.continuousWithinAt
  constructor
  · intro hint
    have hint_ioc : ∫ t in Set.Ioc a b, g t = 0 := by
      rwa [intervalIntegral.integral_of_le hab.le] at hint
    have hinteg : IntegrableOn g (Set.Ioc a b) volume :=
      (hg_cont.intervalIntegrable_of_Icc hab.le).1
    have hae_ioc : g =ᵐ[volume.restrict (Set.Ioc a b)] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun t ↦ leastSquaresLagrangian_nonneg X _) hinteg).mp hint_ioc
    have hae_ioo : g =ᵐ[volume.restrict (Set.Ioo a b)] 0 :=
      MeasureTheory.ae_mono (Measure.restrict_mono Set.Ioo_subset_Ioc_self le_rfl) hae_ioc
    have heq_ioo : Set.EqOn g 0 (Set.Ioo a b) :=
      Measure.eqOn_open_of_ae_eq hae_ioo isOpen_Ioo (hg_cont.mono Set.Ioo_subset_Icc_self)
        continuousOn_const
    have heq_icc : Set.EqOn g 0 (Set.Icc a b) :=
      heq_ioo.of_subset_closure hg_cont continuousOn_const Set.Ioo_subset_Icc_self
        (by rw [closure_Ioo hab.ne])
    intro t ht
    exact (leastSquaresLagrangian_eq_zero_iff X (q t) (deriv q t)).mp (heq_icc ht)
  · intro hsol
    rw [intervalIntegral.integral_of_le hab.le]
    refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    exact (leastSquaresLagrangian_eq_zero_iff X (q t) (deriv q t)).mpr
      (hsol t (Set.Ioc_subset_Icc_self ht))

private theorem hasFDerivAt_leastSquaresLagrangian_vel
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun u ↦ leastSquaresLagrangian X (x, u))
      (∑ j : Fin n, (2 * (y j - X x j)) • coordCLM j) y := by
  have hfun : (fun u ↦ leastSquaresLagrangian X (x, u)) =
      fun u ↦ ∑ j : Fin n, (coordCLM j u - X x j) * (coordCLM j u - X x j) := by
    ext u
    simp only [leastSquaresLagrangian_eq_sum_sq, PiLp.proj_apply, sq]
  rw [hfun]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hlin : HasFDerivAt (fun u ↦ coordCLM j u - X x j) (coordCLM j) y :=
    (coordCLM j).hasFDerivAt.sub_const (X x j)
  simpa only [PiLp.proj_apply, ← add_smul, ← two_mul] using hlin.fun_mul hlin

private theorem fderiv_leastSquaresLagrangian_vel
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun u ↦ leastSquaresLagrangian X (x, u)) y =
      ∑ j : Fin n, (2 * (y j - X x j)) • coordCLM j :=
  (hasFDerivAt_leastSquaresLagrangian_vel X x y).fderiv

/-- Velocity partial derivative `∂L / ∂y^k = 2 * (y^k - X^k(x))` of `leastSquaresLagrangian X`. -/
theorem velPartial_leastSquaresLagrangian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    velPartial (leastSquaresLagrangian X) x y k = 2 * (y k - X x k) := by
  rw [velPartial_apply, FinslerGeometry.partialDeriv_apply, fderiv_leastSquaresLagrangian_vel]
  simp [EuclideanSpace.single]

/-- Second vertical partial derivative `∂²L_X / (∂y^i ∂y^j) = 2 δ_{ij}` of
`leastSquaresLagrangian X`, holding unconditionally without any regularity assumption on `X`. -/
theorem partialDeriv_velPartial_leastSquaresLagrangian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    FinslerGeometry.partialDeriv (fun v ↦ velPartial (leastSquaresLagrangian X) x v j) y i =
      if i = j then 2 else 0 := by
  have hfun : (fun v ↦ velPartial (leastSquaresLagrangian X) x v j) =
      fun v ↦ 2 * (coordCLM j v - X x j) := by
    ext v; exact velPartial_leastSquaresLagrangian X x v j
  have hd : HasFDerivAt (fun v ↦ 2 * (coordCLM j v - X x j)) ((2 : ℝ) • coordCLM j) y :=
    ((coordCLM j).hasFDerivAt.sub_const (X x j)).const_mul 2
  rw [hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
  simp [EuclideanSpace.single, eq_comm]

/-- The fundamental metric matrix `lagrangianMetricMatrix (leastSquaresLagrangian X) x y` equals
the identity matrix `1`. -/
theorem lagrangianMetricMatrix_leastSquaresLagrangian
    (X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x y : EuclideanSpace ℝ (Fin n)) :
    lagrangianMetricMatrix (leastSquaresLagrangian X) x y = 1 := by
  ext i j
  rw [lagrangianMetricMatrix_apply, partialDeriv_velPartial_leastSquaresLagrangian,
    Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

private theorem hasFDerivAt_leastSquaresLagrangian_pos
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z ↦ leastSquaresLagrangian X (z, y))
      (∑ j : Fin n, (-2 * (y j - X x j)) • ((coordCLM j).comp (fderiv ℝ X x))) x := by
  have hfun : (fun z ↦ leastSquaresLagrangian X (z, y)) =
      fun z ↦ ∑ j : Fin n, (y j - coordCLM j (X z)) * (y j - coordCLM j (X z)) := by
    ext z
    simp only [leastSquaresLagrangian_eq_sum_sq, PiLp.proj_apply, sq]
  rw [hfun]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  have hcoord : HasFDerivAt (fun z ↦ coordCLM j (X z))
      ((coordCLM j).comp (fderiv ℝ X x)) x :=
    (coordCLM j).hasFDerivAt.comp x hX.hasFDerivAt
  have hsub : HasFDerivAt (fun z ↦ y j - coordCLM j (X z))
      (-((coordCLM j).comp (fderiv ℝ X x))) x :=
    hcoord.const_sub (y j)
  convert hsub.fun_mul hsub using 1
  ext v
  simp only [PiLp.proj_apply, smul_apply, neg_apply, add_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul]
  ring

/-- Position partial derivative `∂L / ∂x^k = -2 * ∑_j (∂X^j / ∂x^k) * (y^j - X^j(x))` of
`leastSquaresLagrangian X` at a differentiable point `x` of `X`. -/
theorem posPartial_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    posPartial (leastSquaresLagrangian X) x y k =
      -2 * ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j k * (y j - X x j) := by
  rw [posPartial_apply, FinslerGeometry.partialDeriv_apply,
    (hasFDerivAt_leastSquaresLagrangian_pos hX y).fderiv]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply, smul_eq_mul,
    FinslerGeometry.jacobianMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Mixed partial derivative `∂²L / (∂x^j ∂y^k) = -2 * (∂X^k / ∂x^j)` of
`leastSquaresLagrangian X` at a differentiable point `x` of `X`. -/
theorem mixedPartial_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (j k : Fin n) :
    mixedPartial (leastSquaresLagrangian X) x y j k =
      -2 * FinslerGeometry.jacobianMatrix X x k j := by
  rw [mixedPartial_apply]
  have hfun : (fun z ↦ velPartial (leastSquaresLagrangian X) z y k) =
      fun z ↦ 2 * (y k - coordCLM k (X z)) := by
    ext z; exact velPartial_leastSquaresLagrangian X z y k
  have hcoord : HasFDerivAt (fun z ↦ coordCLM k (X z))
      ((coordCLM k).comp (fderiv ℝ X x)) x :=
    (coordCLM k).hasFDerivAt.comp x hX.hasFDerivAt
  have hd : HasFDerivAt (fun z ↦ 2 * (y k - coordCLM k (X z)))
      ((-2 : ℝ) • ((coordCLM k).comp (fderiv ℝ X x))) x := by
    convert (hcoord.const_sub (y k)).const_mul 2 using 1
    ext v
    simp only [smul_apply, neg_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring
  rw [hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
  simp [FinslerGeometry.jacobianMatrix_apply]

/-- **Closed-Form Least-Squares Semispray.** When `X` is differentiable at `x`, the canonical
semispray of `leastSquaresLagrangian X` is
`G^k(x, y) = -(1 / 2) * (∑_j ((∂X^k / ∂x^j) - (∂X^j / ∂x^k)) y^j + ∑_j (∂X^j / ∂x^k) X^j(x))`. -/
theorem lagrangianSemispray_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (k : Fin n) :
    lagrangianSemispray (leastSquaresLagrangian X) x y k =
      -(1 / 2 : ℝ) *
        (∑ j : Fin n,
            (FinslerGeometry.jacobianMatrix X x k j - FinslerGeometry.jacobianMatrix X x j k) *
              y j +
          ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j k * X x j) := by
  rw [lagrangianSemispray_apply, posPartial_leastSquaresLagrangian hX y k]
  simp only [mixedPartial_leastSquaresLagrangian hX y _ k]
  have h1 : ∑ j : Fin n, -2 * FinslerGeometry.jacobianMatrix X x k j * y j -
      -2 * ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j k * (y j - X x j) =
      -2 * (∑ j : Fin n,
          (FinslerGeometry.jacobianMatrix X x k j - FinslerGeometry.jacobianMatrix X x j k) * y j +
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X x j k * X x j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [h1]
  ring

/-! ### 4. Euler--Lagrange Equations, Semispray ODE, and Integral Curves -/

private theorem hasDerivAt_velPartial_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hX : DifferentiableAt ℝ X (q t)) (hq : ContDiffAt ℝ 2 q t) (k : Fin n) :
    HasDerivAt (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k)
      (2 * (deriv (deriv q) t k -
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) k j * deriv q t j)) t := by
  have hfun : (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) =
      fun s ↦ 2 * (coordCLM k (deriv q s) - coordCLM k (X (q s))) := by
    ext s; exact velPartial_leastSquaresLagrangian X (q s) (deriv q s) k
  rw [hfun]
  have hdq : DifferentiableAt ℝ (deriv q) t :=
    (hq.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hdq_coord : HasDerivAt (fun s ↦ coordCLM k (deriv q s)) (deriv (deriv q) t k) t :=
    (coordCLM k).hasFDerivAt.comp_hasDerivAt t hdq.hasDerivAt
  have hXq_coord : HasDerivAt (fun s ↦ coordCLM k (X (q s)))
      (∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) k j * deriv q t j) t := by
    have hq1 : HasDerivAt q (deriv q t) t := (hq.differentiableAt two_ne_zero).hasDerivAt
    have hXq : HasDerivAt (fun s ↦ X (q s)) (fderiv ℝ X (q t) (deriv q t)) t :=
      hX.hasFDerivAt.comp_hasDerivAt t hq1
    have hp : HasDerivAt (fun s ↦ coordCLM k (X (q s))) (fderiv ℝ X (q t) (deriv q t) k) t :=
      (coordCLM k).hasFDerivAt.comp_hasDerivAt t hXq
    have hjac := FinslerGeometry.mulVec_jacobianMatrix_eq_fderiv X (q t) (deriv q t) k
    rw [Matrix.mulVec, dotProduct] at hjac
    exact hjac ▸ hp
  exact (hdq_coord.sub hXq_coord).const_mul 2

/-- **Coordinate Euler--Lagrange to Semispray Identity.** Along a curve `q` that is `C²` at `t`,
where `X` is differentiable at `q t`, the `k`-th Euler--Lagrange residual equals `-2` times
`deriv (deriv q) t k + 2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k`. -/
theorem eulerLagrange_leastSquaresLagrangian_eq_semispray
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hX : DifferentiableAt ℝ X (q t)) (hq : ContDiffAt ℝ 2 q t) (k : Fin n) :
    posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k -
        deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) t =
      -2 * (deriv (deriv q) t k +
        2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k) := by
  rw [posPartial_leastSquaresLagrangian hX (deriv q t) k,
    (hasDerivAt_velPartial_leastSquaresLagrangian hX hq k).deriv,
    lagrangianSemispray_leastSquaresLagrangian hX (deriv q t) k]
  have hsplit :
      ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) j k * (deriv q t j - X (q t) j) -
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) k j * deriv q t j =
      -(∑ j : Fin n,
          (FinslerGeometry.jacobianMatrix X (q t) k j -
            FinslerGeometry.jacobianMatrix X (q t) j k) * deriv q t j +
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) j k * X (q t) j) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith [hsplit]

/-- Equivalence between the coordinate Euler--Lagrange equations of `leastSquaresLagrangian X` and
the geometric semispray ODE `q''^k + 2 G^k(q, q') = 0`. -/
theorem eulerLagrange_coord_iff_semispray_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hX : DifferentiableAt ℝ X (q t)) (hq : ContDiffAt ℝ 2 q t) :
    (∀ k : Fin n, posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k -
        deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) t = 0) ↔
      ∀ k : Fin n, deriv (deriv q) t k +
        2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k = 0 := by
  refine forall_congr' fun k ↦ ?_
  rw [eulerLagrange_leastSquaresLagrangian_eq_semispray hX hq k]
  have hne : (-2 : ℝ) ≠ 0 := by norm_num
  exact mul_eq_zero_iff_left hne

/-- Equivalence between `TauCeti`'s Fréchet Euler--Lagrange equation for `leastSquaresLagrangian X`
at `t` and the coordinate Euler--Lagrange system. -/
theorem hasDerivAt_fderiv_leastSquaresLagrangian_iff_coord
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hX : DifferentiableAt ℝ X (q t)) (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ leastSquaresLagrangian X (q s, u)) (deriv q s))
        (fderiv ℝ (fun z ↦ leastSquaresLagrangian X (z, deriv q t)) (q t)) t ↔
      ∀ k : Fin n, posPartial (leastSquaresLagrangian X) (q t) (deriv q t) k -
        deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) t = 0 := by
  have hmom_eq : (fun s ↦ fderiv ℝ (fun u ↦ leastSquaresLagrangian X (q s, u)) (deriv q s)) =
      fun s ↦ ∑ k : Fin n,
        velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k • coordCLM k := by
    ext s v
    rw [fderiv_leastSquaresLagrangian_vel]
    simp only [sum_apply, smul_apply, PiLp.proj_apply, smul_eq_mul,
      velPartial_leastSquaresLagrangian]
  have hmom_deriv :
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ leastSquaresLagrangian X (q s, u)) (deriv q s))
        (∑ k : Fin n,
          deriv (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) k) t •
            coordCLM k) t := by
    rw [hmom_eq]
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    have hk := (hasDerivAt_velPartial_leastSquaresLagrangian hX hq k).differentiableAt.hasDerivAt
    exact hk.smul_const (coordCLM k)
  constructor
  · intro hEL k
    have heq := hmom_deriv.unique hEL
    have hk := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single k 1)) heq
    simp only [sum_apply, smul_apply, PiLp.proj_apply, single_coord, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hk
    rw [posPartial_apply, FinslerGeometry.partialDeriv_apply, ← hk, sub_self]
  · intro hcoord
    refine hmom_deriv.congr_deriv (euclideanSpace_clm_ext fun k ↦ ?_)
    have hk := sub_eq_zero.mp (hcoord k)
    simp only [sum_apply, smul_apply, PiLp.proj_apply, single_coord, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← hk, posPartial_apply, FinslerGeometry.partialDeriv_apply]

/-- Equivalence between `TauCeti`'s Fréchet Euler--Lagrange equation for `leastSquaresLagrangian X`
at `t` and the geometric semispray ODE `q''^k + 2 G^k(q, q') = 0`. -/
theorem hasDerivAt_fderiv_leastSquaresLagrangian_iff_semispray
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hX : DifferentiableAt ℝ X (q t)) (hq : ContDiffAt ℝ 2 q t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ leastSquaresLagrangian X (q s, u)) (deriv q s))
        (fderiv ℝ (fun z ↦ leastSquaresLagrangian X (z, deriv q t)) (q t)) t ↔
      ∀ k : Fin n, deriv (deriv q) t k +
        2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k = 0 :=
  (hasDerivAt_fderiv_leastSquaresLagrangian_iff_coord hX hq).trans
    (eulerLagrange_coord_iff_semispray_leastSquaresLagrangian hX hq)

/-- **Hamilton's Principle for the Least-Squares Semispray.** For a `C²` vector field `X` and a
curve `q` that is `C²` on `uIcc a b`, `q` is a stationary curve of the least-squares action
(`TauCeti.IsActionStationary 2`) if and only if it satisfies the semispray ODE on `uIoo a b`. -/
theorem isActionStationary_leastSquaresLagrangian_iff_semispray
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hX : ContDiff ℝ 2 X) (hq : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 q t) :
    TauCeti.IsActionStationary 2 (fun _ ↦ leastSquaresLagrangian X) q a b ↔
      ∀ t ∈ Set.uIoo a b, ∀ k : Fin n, deriv (deriv q) t k +
        2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k = 0 := by
  have hL : ∀ t ∈ Set.uIcc a b,
      ContDiffAt ℝ 2 (uncurry (fun _ : ℝ ↦ leastSquaresLagrangian X))
        (t, (q t, deriv q t)) := fun t _ ↦
    ((contDiff_leastSquaresLagrangian hX).comp contDiff_snd).contDiffAt
  rw [TauCeti.isActionStationary_iff_eulerLagrange le_rfl (by simp) hq hL]
  exact forall₂_congr fun t ht ↦
    hasDerivAt_fderiv_leastSquaresLagrangian_iff_semispray
      (hX.differentiable two_ne_zero (q t)) (hq t (Set.uIoo_subset_uIcc_self ht))

/-- Every global integral curve `∀ t, HasDerivAt q (X (q t)) t` of a `C²` vector field `X` is
automatically `C²` (`ContDiff ℝ 2 q`). -/
theorem contDiff_two_of_hasDerivAt_vectorField
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiff ℝ 2 X) (hode : ∀ t, HasDerivAt q (X (q t)) t) :
    ContDiff ℝ 2 q := by
  have hdiff : Differentiable ℝ q := fun t ↦ (hode t).differentiableAt
  have hderiv : deriv q = X ∘ q := funext fun t ↦ (hode t).deriv
  have hq1 : ContDiff ℝ 1 q :=
    contDiff_one_iff_deriv.mpr ⟨hdiff, hderiv ▸ hX.continuous.comp hdiff.continuous⟩
  rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨hdiff, by simp, hderiv ▸ (hX.of_le one_le_two).comp hq1⟩

/-- Every integral curve `∀ t, HasDerivAt q (X (q t)) t` satisfies the least-squares semispray ODE
at every point `t` where `X` is differentiable at `q t`. -/
theorem semispray_ode_leastSquaresLagrangian_of_hasDerivAt
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)}
    (hode : ∀ t, HasDerivAt q (X (q t)) t) {t : ℝ}
    (hX : DifferentiableAt ℝ X (q t)) (k : Fin n) :
    deriv (deriv q) t k +
      2 * lagrangianSemispray (leastSquaresLagrangian X) (q t) (deriv q t) k = 0 := by
  have hderiv_eq : deriv q = fun s ↦ X (q s) := funext fun s ↦ (hode s).deriv
  have hddq : HasDerivAt (deriv q) (fderiv ℝ X (q t) (X (q t))) t := by
    rw [hderiv_eq]
    exact hX.hasFDerivAt.comp_hasDerivAt t (hode t)
  have hcoord : deriv (deriv q) t k =
      ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) k j * X (q t) j := by
    rw [hddq.deriv, ← FinslerGeometry.mulVec_jacobianMatrix_eq_fderiv X (q t) (X (q t)) k,
      Matrix.mulVec, dotProduct]
  rw [hcoord, (hode t).deriv, lagrangianSemispray_leastSquaresLagrangian hX (X (q t)) k]
  have hcancel :
      ∑ j : Fin n,
          (FinslerGeometry.jacobianMatrix X (q t) k j -
            FinslerGeometry.jacobianMatrix X (q t) j k) * X (q t) j +
        ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) j k * X (q t) j =
      ∑ j : Fin n, FinslerGeometry.jacobianMatrix X (q t) k j * X (q t) j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hcancel]
  ring

/-- Any curve `q` that is `C²` on `uIcc a b` and solves `deriv q t = X (q t)` on `uIoo a b` for a
`C²` vector field `X` is a stationary point of the least-squares action on `[a, b]`. -/
theorem isActionStationary_leastSquaresLagrangian_of_deriv_eq
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)} {a b : ℝ}
    (hX : ContDiff ℝ 2 X) (hq : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 q t)
    (hode : ∀ t ∈ Set.uIoo a b, deriv q t = X (q t)) :
    TauCeti.IsActionStationary 2 (fun _ ↦ leastSquaresLagrangian X) q a b := by
  rw [isActionStationary_leastSquaresLagrangian_iff_semispray hX hq]
  intro t ht k
  have hqt : ContDiffAt ℝ 2 q t := hq t (Set.uIoo_subset_uIcc_self ht)
  have hXt : DifferentiableAt ℝ X (q t) := hX.differentiable two_ne_zero (q t)
  refine (eulerLagrange_coord_iff_semispray_leastSquaresLagrangian hXt hqt).mp (fun j ↦ ?_) k
  have hpos : posPartial (leastSquaresLagrangian X) (q t) (deriv q t) j = 0 := by
    rw [posPartial_leastSquaresLagrangian hXt, hode t ht]
    simp
  have hvel_ev : (fun s ↦ velPartial (leastSquaresLagrangian X) (q s) (deriv q s) j) =ᶠ[𝓝 t]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    rw [velPartial_leastSquaresLagrangian, hode s hs, sub_self, mul_zero]
  rw [hpos, hvel_ev.deriv_eq, deriv_const, sub_self]

/-- Every global integral curve `∀ t, HasDerivAt q (X (q t)) t` of a `C²` vector field `X` is a
stationary point of `TauCeti.lagrangianAction` for `leastSquaresLagrangian X` on every interval. -/
theorem isActionStationary_leastSquaresLagrangian_of_hasDerivAt
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {q : ℝ → EuclideanSpace ℝ (Fin n)}
    (hX : ContDiff ℝ 2 X) (hode : ∀ t, HasDerivAt q (X (q t)) t) (a b : ℝ) :
    TauCeti.IsActionStationary 2 (fun _ ↦ leastSquaresLagrangian X) q a b :=
  isActionStationary_leastSquaresLagrangian_of_deriv_eq hX
    (fun _ _ ↦ (contDiff_two_of_hasDerivAt_vectorField hX hode).contDiffAt)
    (fun t _ ↦ (hode t).deriv)

/-! ### 5. Nonlinear Connection, Cartan d-Torsions, and Yang--Mills Vanishing for Least Squares -/

/-- **Closed-Form Canonical Nonlinear Connection.** At any differentiable point `x` of `X`, the
canonical nonlinear connection of `leastSquaresLagrangian X` is `-(1 / 2) • (J(x) - J(x)ᵀ)`,
independent of the fiber velocity `y`. -/
theorem lagrangianNonlinearConn_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) :
    lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y =
      -(1 / 2 : ℝ) • (FinslerGeometry.jacobianMatrix X x - (FinslerGeometry.jacobianMatrix X x)ᵀ) :=
  by
  ext i j
  rw [lagrangianNonlinearConn_apply]
  let J := FinslerGeometry.jacobianMatrix X x
  have hfun : (fun v ↦ lagrangianSemispray (leastSquaresLagrangian X) x v i) =
      fun v ↦ -(1 / 2 : ℝ) *
        (∑ r : Fin n, (J i r - J r i) * coordCLM r v + ∑ r : Fin n, J r i * X x r) := by
    ext v; exact lagrangianSemispray_leastSquaresLagrangian hX v i
  have hlin : HasFDerivAt (fun v ↦ ∑ r : Fin n, (J i r - J r i) * coordCLM r v)
      (∑ r : Fin n, (J i r - J r i) • coordCLM r) y :=
    HasFDerivAt.fun_sum fun r _ ↦ (coordCLM r).hasFDerivAt.const_mul (J i r - J r i)
  have hd : HasFDerivAt
      (fun v ↦ -(1 / 2 : ℝ) *
        (∑ r : Fin n, (J i r - J r i) * coordCLM r v + ∑ r : Fin n, J r i * X x r))
      ((-(1 / 2 : ℝ)) • ∑ r : Fin n, (J i r - J r i) • coordCLM r) y :=
    (hlin.add_const _).const_mul (-(1 / 2 : ℝ))
  rw [hfun, FinslerGeometry.partialDeriv_apply, hd.fderiv]
  simp [J, EuclideanSpace.single, neg_mul]

/-- Fiber-velocity independence of `lagrangianNonlinearConn` for `leastSquaresLagrangian X`. -/
theorem lagrangianNonlinearConn_leastSquaresLagrangian_indep
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y₁ y₂ : EuclideanSpace ℝ (Fin n)) :
    lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y₁ =
      lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y₂ := by
  rw [lagrangianNonlinearConn_leastSquaresLagrangian hX y₁,
    lagrangianNonlinearConn_leastSquaresLagrangian hX y₂]

/-- Skew-symmetry `Nᵀ = -N` of the canonical nonlinear connection of `leastSquaresLagrangian X`. -/
theorem transpose_lagrangianNonlinearConn_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) :
    (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y)ᵀ =
      -lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y := by
  rw [lagrangianNonlinearConn_leastSquaresLagrangian hX y]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.sub_apply,
    smul_eq_mul]
  ring

/-- Entrywise skew-symmetry `(N_X)^j_i(x, y) = -(N_X)^i_j(x, y)` of the canonical nonlinear
connection of `leastSquaresLagrangian X`. -/
theorem lagrangianNonlinearConn_leastSquaresLagrangian_swap
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y j i =
      -lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y i j := by
  have h := congrFun (congrFun (transpose_lagrangianNonlinearConn_leastSquaresLagrangian hX y) i) j
  simpa only [Matrix.transpose_apply, Matrix.neg_apply] using h

/-- Diagonal vanishing `(N_X)^i_i(x, y) = 0` of the canonical nonlinear connection of
`leastSquaresLagrangian X`. -/
theorem lagrangianNonlinearConn_leastSquaresLagrangian_self
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y i i = 0 := by
  linarith [lagrangianNonlinearConn_leastSquaresLagrangian_swap hX y i i]

/-- At any differentiable point `x` of `X`, the canonical nonlinear connection of
`leastSquaresLagrangian X` vanishes at `(x, y)` if and only if `jacobianMatrix X x` is
symmetric. -/
theorem lagrangianNonlinearConn_leastSquaresLagrangian_eq_zero_iff
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) :
    lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) x y = 0 ↔
      (FinslerGeometry.jacobianMatrix X x).IsSymm := by
  rw [lagrangianNonlinearConn_leastSquaresLagrangian hX y, smul_eq_zero,
    or_iff_right (by norm_num : -(1 / 2 : ℝ) ≠ 0), sub_eq_zero, eq_comm]
  rfl

/-- Spatial partial derivative of the `(i, j)` component of the canonical nonlinear connection of
`leastSquaresLagrangian X` when `X` is `C²` at `x`. -/
theorem partialDeriv_lagrangianNonlinearConn_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (y : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    FinslerGeometry.partialDeriv
        (fun z ↦ lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) z y i j)
        x k =
      -(1 / 2 : ℝ) *
        (FinslerGeometry.partialDeriv2 X x i j k - FinslerGeometry.partialDeriv2 X x j i k) := by
  have hev : (fun z ↦
      lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) z y i j) =ᶠ[𝓝 x]
      fun z ↦ -(1 / 2 : ℝ) *
        (FinslerGeometry.partialDeriv (fun u ↦ X u i) z j -
          FinslerGeometry.partialDeriv (fun u ↦ X u j) z i) := by
    filter_upwards [hX.eventually (by simp)] with z hz
    have hzd : DifferentiableAt ℝ X z := hz.differentiableAt two_ne_zero
    rw [lagrangianNonlinearConn_leastSquaresLagrangian hzd y]
    simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul, neg_mul,
      FinslerGeometry.jacobianMatrix_eq_partialDeriv hzd]
  have hdiff_pd : ∀ a b : Fin n,
      DifferentiableAt ℝ (fun z ↦ FinslerGeometry.partialDeriv (fun u ↦ X u a) z b) x := by
    intro a b
    have hca : ContDiffAt ℝ 2 (fun u ↦ coordCLM a (X u)) x :=
      (coordCLM a).contDiff.contDiffAt.comp x hX
    have hfa : DifferentiableAt ℝ (fderiv ℝ (fun u ↦ X u a)) x :=
      (hca.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b 1)).differentiableAt.comp x hfa
  rw [FinslerGeometry.partialDeriv_apply, hev.fderiv_eq]
  have hsub : HasFDerivAt
      (fun z ↦ FinslerGeometry.partialDeriv (fun u ↦ X u i) z j -
        FinslerGeometry.partialDeriv (fun u ↦ X u j) z i)
      (fderiv ℝ (fun z ↦ FinslerGeometry.partialDeriv (fun u ↦ X u i) z j) x -
        fderiv ℝ (fun z ↦ FinslerGeometry.partialDeriv (fun u ↦ X u j) z i) x) x :=
    (hdiff_pd i j).hasFDerivAt.fun_sub (hdiff_pd j i).hasFDerivAt
  have hd := hsub.const_mul (-(1 / 2 : ℝ))
  rw [hd.fderiv]
  simp only [smul_apply, sub_apply, smul_eq_mul]
  rw [← FinslerGeometry.partialDeriv_apply, ← FinslerGeometry.partialDeriv_apply,
    FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2 hX i j k,
    FinslerGeometry.partialDeriv_partialDeriv_eq_partialDeriv2 hX j i k]

/-- **Closed-Form Cartan d-Torsion Formula.** When `X` is `C²` at `x`, the Cartan d-torsion of the
canonical nonlinear connection of `leastSquaresLagrangian X` is
`R^i_{jk}(x, y) = -(1 / 2) * (∂²X^k / ∂x^i ∂x^j - ∂²X^j / ∂x^i ∂x^k)`, independent of `y`. -/
theorem lagrangianDTorsion_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (y : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    lagrangianDTorsion
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y i j k =
      -(1 / 2 : ℝ) *
        (FinslerGeometry.partialDeriv2 X x k i j - FinslerGeometry.partialDeriv2 X x j i k) := by
  have hXd : DifferentiableAt ℝ X x := hX.differentiableAt two_ne_zero
  rw [lagrangianDTorsion_apply]
  rw [horizDeriv_eq_posPartial_of_const_vel _
      (fun v ↦ by
        dsimp only
        rw [lagrangianNonlinearConn_leastSquaresLagrangian_indep hXd v y]) k,
    horizDeriv_eq_posPartial_of_const_vel _
      (fun v ↦ by
        dsimp only
        rw [lagrangianNonlinearConn_leastSquaresLagrangian_indep hXd v y]) j]
  rw [posPartial_apply, posPartial_apply,
    partialDeriv_lagrangianNonlinearConn_leastSquaresLagrangian hX y i j k,
    partialDeriv_lagrangianNonlinearConn_leastSquaresLagrangian hX y i k j,
    FinslerGeometry.partialDeriv2_comm hX i k j]
  ring

/-- **Cyclic Derivative Identity for Cartan d-Torsion.** When `X` is `C²` at `x`,
`R^i_{jk}(x, y) = -∂N^j_k(x, 0) / ∂x^i`. -/
theorem lagrangianDTorsion_leastSquaresLagrangian_eq_neg_partialDeriv
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (y : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    lagrangianDTorsion
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y i j k =
      -FinslerGeometry.partialDeriv
        (fun z ↦ lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) z 0 j k)
        x i := by
  rw [lagrangianDTorsion_leastSquaresLagrangian hX y i j k,
    partialDeriv_lagrangianNonlinearConn_leastSquaresLagrangian hX 0 j k i,
    FinslerGeometry.partialDeriv2_comm hX j k i,
    FinslerGeometry.partialDeriv2_comm hX k j i]
  ring

/-- **Contravariant-Slice Identity for Cartan d-Torsion.** When `X` is `C²` at `x`, the
contravariant-index matrix slice `(i, j) ↦ R^k_{ji}(x, y)` coincides with `∂N^i_j(x, 0) / ∂x^k`. -/
theorem lagrangianDTorsion_leastSquaresLagrangian_eq_partialDeriv
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : ContDiffAt ℝ 2 X x)
    (y : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    lagrangianDTorsion
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y k j i =
      FinslerGeometry.partialDeriv
        (fun z ↦ lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X)) z 0 i j)
        x k := by
  rw [lagrangianDTorsion_leastSquaresLagrangian hX y k j i,
    partialDeriv_lagrangianNonlinearConn_leastSquaresLagrangian hX 0 i j k,
    FinslerGeometry.partialDeriv2_comm hX i k j,
    FinslerGeometry.partialDeriv2_comm hX j k i]

/-- Explicit Jacobian-curl formula `(1 / 8) * ∑ i, ∑ j, (J_{ij} - J_{ji}) ^ 2` for the Lagrangian
Yang--Mills energy of `leastSquaresLagrangian X`. -/
theorem yangMillsEnergy_leastSquaresLagrangian
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) :
    yangMillsEnergy
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y =
      (1 / 8 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
        (FinslerGeometry.jacobianMatrix X x i j - FinslerGeometry.jacobianMatrix X x j i) ^ 2 := by
  rw [yangMillsEnergy_eq_sum_sq, lagrangianNonlinearConn_leastSquaresLagrangian hX y,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- Three-dimensional Jacobian-curl formula for the Lagrangian Yang--Mills energy of
`leastSquaresLagrangian X`. -/
theorem yangMillsEnergy_leastSquaresLagrangian_fin_three
    {X : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin 3)) :
    yangMillsEnergy
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y =
      (1 / 4 : ℝ) *
        ((FinslerGeometry.jacobianMatrix X x 0 1 - FinslerGeometry.jacobianMatrix X x 1 0) ^ 2 +
          (FinslerGeometry.jacobianMatrix X x 0 2 - FinslerGeometry.jacobianMatrix X x 2 0) ^ 2 +
          (FinslerGeometry.jacobianMatrix X x 1 2 - FinslerGeometry.jacobianMatrix X x 2 1) ^ 2) :=
  by
  have hskew := transpose_lagrangianNonlinearConn_leastSquaresLagrangian hX y
  rw [yangMillsEnergy_fin_three_of_skew hskew, lagrangianNonlinearConn_leastSquaresLagrangian hX y]
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
  ring

/-- **Yang--Mills Vanishing Characterization.** When `X` is differentiable at `x`, the Lagrangian
Yang--Mills energy of `leastSquaresLagrangian X` vanishes at `(x, y)` if and only if the Jacobian
matrix `FinslerGeometry.jacobianMatrix X x` is symmetric. -/
theorem yangMillsEnergy_leastSquaresLagrangian_eq_zero_iff
    {X : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hX : DifferentiableAt ℝ X x)
    (y : EuclideanSpace ℝ (Fin n)) :
    yangMillsEnergy
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian X))) x y = 0 ↔
      (FinslerGeometry.jacobianMatrix X x).IsSymm := by
  rw [yangMillsEnergy_eq_zero_iff, lagrangianNonlinearConn_leastSquaresLagrangian hX y,
    smul_eq_zero, or_iff_right (by norm_num : -(1 / 2 : ℝ) ≠ 0), sub_eq_zero, eq_comm]
  rfl

end LeastSquaresLagrangian

/-! ### 6. Concrete Non-Degenerate Positive and Negative Witnesses on `ℝ²` -/

section Witnesses

/-- Planar rotation vector field `X(x₀, x₁) = (-x₁, x₀)` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarRotationField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(-x 1), x 0]

/-- Definitional formula for `PaperLib.LagrangeHamilton.planarRotationField`. -/
theorem planarRotationField_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotationField x = WithLp.toLp 2 ![(-x 1), x 0] := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.planarRotationField`. -/
@[grind =]
theorem planarRotationField_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarRotationField x i = (![-x 1, x 0] : Fin 2 → ℝ) i := by rfl

/-- The planar rotation vector field is `C^∞`. -/
theorem contDiff_planarRotationField : ContDiff ℝ ∞ planarRotationField := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -(PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hL : planarRotationField = L := by
    ext x i
    fin_cases i <;> simp [L, planarRotationField_apply, EuclideanSpace.single]
  rw [hL]
  exact L.contDiff

/-- Jacobian matrix `[[0, -1], [1, 0]]` of `planarRotationField`. -/
theorem jacobianMatrix_planarRotationField (x : EuclideanSpace ℝ (Fin 2)) :
    FinslerGeometry.jacobianMatrix planarRotationField x =
      Matrix.of ![![(0 : ℝ), -1], ![1, 0] ] := by
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -(PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
      (PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  have hL : planarRotationField = L := by
    ext z i
    fin_cases i <;> simp [L, planarRotationField_apply, EuclideanSpace.single]
  ext i j
  rw [FinslerGeometry.jacobianMatrix_apply, hL, L.hasFDerivAt.fderiv]
  fin_cases i <;> fin_cases j <;> simp [L, EuclideanSpace.single]

/-- Nonzero skew-symmetric canonical nonlinear connection `[[0, 1], [-1, 0]]` of
`planarRotationField`. -/
theorem lagrangianNonlinearConn_planarRotationField (x y : EuclideanSpace ℝ (Fin 2)) :
    lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian planarRotationField))
        x y = Matrix.of ![![(0 : ℝ), 1], ![-1, 0] ] := by
  have hd : DifferentiableAt ℝ planarRotationField x :=
    contDiff_planarRotationField.differentiable (by simp) x
  rw [lagrangianNonlinearConn_leastSquaresLagrangian hd y, jacobianMatrix_planarRotationField]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply,
    smul_eq_mul]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Positive witness: `planarRotationField` produces nonzero canonical nonlinear connection and
unit Yang--Mills energy `yangMillsEnergy = 1` everywhere on `ℝ² × ℝ²`. -/
theorem yangMillsEnergy_planarRotationField (x y : EuclideanSpace ℝ (Fin 2)) :
    lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian planarRotationField))
        x y ≠ 0 ∧
      yangMillsEnergy
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian planarRotationField)))
        x y = 1 := by
  refine ⟨?_, ?_⟩
  · intro h0
    have h01 := congrFun (congrFun h0 0) 1
    rw [lagrangianNonlinearConn_planarRotationField] at h01
    norm_num at h01
  · rw [yangMillsEnergy_eq_sum_sq, lagrangianNonlinearConn_planarRotationField, Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

/-- Unit-circle curve `q(t) = (cos t, sin t)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planarCircleCurve (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- Definitional formula for `PaperLib.LagrangeHamilton.planarCircleCurve`. -/
theorem planarCircleCurve_def (t : ℝ) :
    planarCircleCurve t = WithLp.toLp 2 ![Real.cos t, Real.sin t] := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.planarCircleCurve`. -/
@[grind =]
theorem planarCircleCurve_apply (t : ℝ) (i : Fin 2) :
    planarCircleCurve t i = (![Real.cos t, Real.sin t] : Fin 2 → ℝ) i := by rfl

/-- Non-vacuous joint dynamical/variational witness: `planarCircleCurve` is an integral curve of
`planarRotationField`, achieves zero least-squares action on every `[a, b]` (`a ≤ b`), and is a
stationary point (`TauCeti.IsActionStationary 2`) on every interval. -/
theorem planarCircleCurve_solves_planarRotationField (a b : ℝ) :
    (∀ t, HasDerivAt planarCircleCurve (planarRotationField (planarCircleCurve t)) t) ∧
      (a ≤ b → TauCeti.lagrangianAction (fun _ ↦ leastSquaresLagrangian planarRotationField)
        planarCircleCurve a b = 0) ∧
      TauCeti.IsActionStationary 2 (fun _ ↦ leastSquaresLagrangian planarRotationField)
        planarCircleCurve a b := by
  have hode : ∀ t, HasDerivAt planarCircleCurve (planarRotationField (planarCircleCurve t)) t := by
    intro t
    have h0 := (Real.hasDerivAt_cos t).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
    have h1 := (Real.hasDerivAt_sin t).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    have hsum := h0.fun_add h1
    have hcurve : planarCircleCurve = fun s ↦
        Real.cos s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
          Real.sin s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext s i
      fin_cases i <;> simp [planarCircleCurve_apply, EuclideanSpace.single]
    have hvec : -Real.sin t • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        Real.cos t • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) =
        planarRotationField (planarCircleCurve t) := by
      ext i
      fin_cases i <;> simp [planarRotationField_apply, planarCircleCurve_apply,
        EuclideanSpace.single]
    rwa [← hcurve, hvec] at hsum
  have hX2 : ContDiff ℝ 2 planarRotationField := contDiff_planarRotationField.of_le (by simp)
  refine ⟨hode, fun hab ↦ ?_,
    isActionStationary_leastSquaresLagrangian_of_hasDerivAt hX2 hode a b⟩
  rcases hab.eq_or_lt with rfl | hlt
  · exact TauCeti.lagrangianAction_same _ _ _
  · exact (lagrangianAction_leastSquaresLagrangian_eq_zero_iff hlt hX2.continuous
      fun t _ ↦ ((contDiff_two_of_hasDerivAt_vectorField hX2 hode).of_le one_le_two).contDiffAt).mpr
      fun t _ ↦ (hode t).deriv

/-- Radial gradient vector field `X(x) = -x` on `EuclideanSpace ℝ (Fin 2)`. -/
def planarRadialField (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := -x

/-- Definitional formula for `PaperLib.LagrangeHamilton.planarRadialField`. -/
theorem planarRadialField_def (x : EuclideanSpace ℝ (Fin 2)) : planarRadialField x = -x := by rfl

/-- Coordinate evaluation of `PaperLib.LagrangeHamilton.planarRadialField`. -/
@[grind =]
theorem planarRadialField_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    planarRadialField x i = -x i := by rfl

/-- Negative/curl-free witness: `planarRadialField` has symmetric Jacobian `-1`, vanishing
canonical nonlinear connection `N = 0`, and zero Yang--Mills energy `yangMillsEnergy = 0`. -/
theorem yangMillsEnergy_planarRadialField (x y : EuclideanSpace ℝ (Fin 2)) :
    (FinslerGeometry.jacobianMatrix planarRadialField x).IsSymm ∧
      lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian planarRadialField))
        x y = 0 ∧
      yangMillsEnergy
        (lagrangianNonlinearConn (lagrangianSemispray (leastSquaresLagrangian planarRadialField)))
        x y = 0 := by
  have hfn : planarRadialField = fun z ↦ -z := by rfl
  have hd : DifferentiableAt ℝ planarRadialField x := by
    rw [hfn]; exact differentiableAt_id.neg
  have hJ : FinslerGeometry.jacobianMatrix planarRadialField x = -1 := by
    ext i j
    have hf : HasFDerivAt planarRadialField (-(ContinuousLinearMap.id ℝ _)) x := by
      rw [hfn]; exact (hasFDerivAt_id x).neg
    rw [FinslerGeometry.jacobianMatrix_apply, hf.fderiv]
    simp only [neg_apply, ContinuousLinearMap.id_apply, WithLp.ofLp_neg, Pi.neg_apply,
      single_coord, Matrix.neg_apply, Matrix.one_apply]
  have hsymm : (FinslerGeometry.jacobianMatrix planarRadialField x).IsSymm := by
    rw [hJ, Matrix.IsSymm, transpose_neg, transpose_one]
  refine ⟨hsymm, ?_, (yangMillsEnergy_leastSquaresLagrangian_eq_zero_iff hd y).mpr hsymm⟩
  rw [lagrangianNonlinearConn_leastSquaresLagrangian hd y, hsymm.eq, sub_self, smul_zero]

end Witnesses

end PaperLib.LagrangeHamilton
