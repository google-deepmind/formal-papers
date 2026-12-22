module

public import PaperLib.Optimization.FirstOrder.ExactLineSearch
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Steepest Descent and Cyclic Steepest Descent on Strictly Convex Quadratics

Reusable finite-dimensional optimization infrastructure for exact steepest descent and cyclic
steepest descent (CSD) on strictly convex quadratic objectives over genuine Euclidean $\ell_2$
spaces `EuclideanSpace ℝ ι`:

- Coordinate-free Euclidean matrix action `Optimization.euclideanLin` (requiring no
  `[DecidableEq ι]`), diagonal evaluation, `Matrix.toEuclideanLin` agreement, inner-product
  symmetry, and positive-definite invertibility bridges (`Matrix.PosDef.isSymm_real`,
  `Optimization.isUnit_det_of_posDef`).
- Quadratic objective `Optimization.quadSteepestObj` ($q(x) = \frac{1}{2}\langle x, Ax\rangle -
  \langle c, x\rangle$), algebraic gradient `Optimization.quadGrad` ($g = Ax - c$), global
  minimizer `Optimization.quadMinimizer` ($x_* = A^{-1}c$), error vector `Optimization.quadError`
  ($e = x - x_*$), and Rayleigh exact stepsize `Optimization.quadExactStepsize`
  ($\alpha^{\mathrm{SD}} = \langle g, g\rangle / \langle g, Ag\rangle$).
- Hilbert-space calculus gradient `HasGradientAt`, strict convexity `StrictConvexOn`, second-order
  Taylor and quadratic growth identities around `Optimization.quadMinimizer`, optimal objective
  value formulas, Rayleigh sandwich bounds, global minimizer uniqueness, and exact line-search
  decrease, optimality, and strict uniqueness via `Optimization.descentLineObj` and
  `Optimization.IsExactLineSearchStep`.
- Cyclic steepest descent `Optimization.cyclicSteepestDescent` with cycle length `m`, auxiliary
  trajectories `Optimization.csdGrad`, `Optimization.csdError`, and `Optimization.csdStepsize`,
  single-step and polynomial cycle-block operator-power recurrences, stationary absorption, and
  single-eigenspace and one-dimensional exact one-step termination.

## Main declarations

- **Euclidean matrix action & SPD bridges**: `Matrix.PosDef.isSymm_real`,
  `Optimization.euclideanLin`, `Optimization.euclideanLin_def`, `Optimization.euclideanLin_ofLp`,
  `Optimization.euclideanLin_apply_coord`, `Optimization.euclideanLin_zero`,
  `Optimization.euclideanLin_one`, `Optimization.euclideanLin_add`,
  `Optimization.euclideanLin_sub`, `Optimization.euclideanLin_smul`,
  `Optimization.euclideanLin_mul`, `Optimization.euclideanLin_mul_apply`,
  `Optimization.euclideanLin_diagonal`, `Optimization.euclideanLin_eq_toEuclideanLin`,
  `Optimization.inner_eq_dotProduct_ofLp`, `Optimization.inner_euclideanLin_right`,
  `Optimization.inner_euclideanLin_left`, `Optimization.inner_euclideanLin_symm`,
  `Optimization.inner_euclideanLin_symm_of_isHermitian`,
  `Optimization.inner_euclideanLin_symm_of_posDef`, `Optimization.inner_euclideanLin_diagonal`,
  `Optimization.inner_euclideanLin_nonneg_of_posSemidef`,
  `Optimization.inner_euclideanLin_pos_of_posDef`,
  `Optimization.inner_euclideanLin_nonneg_of_posDef`,
  `Optimization.inner_euclideanLin_eq_zero_iff_of_posDef`,
  `Optimization.euclideanLin_injective_of_posDef`,
  `Optimization.euclideanLin_eq_zero_iff_of_posDef`, `Optimization.isUnit_det_of_posDef`,
  `Optimization.euclideanLin_inv_euclideanLin_of_posDef`,
  `Optimization.euclideanLin_euclideanLin_inv_of_posDef`,
  `Optimization.euclideanLin_inv_of_eigenvector`.
- **Quadratic objective, gradient, minimizer, error & exact stepsize**:
  `Optimization.quadSteepestObj`, `Optimization.quadGrad`, `Optimization.quadGrad_sub_smul`,
  `Optimization.quadGrad_steepestDescentStep`, `Optimization.quadMinimizer`,
  `Optimization.quadGrad_quadMinimizer_of_posDef`, `Optimization.quadGrad_eq_zero_iff_of_posDef`,
  `Optimization.quadError`, `Optimization.quadGrad_eq_euclideanLin_quadError_of_posDef`,
  `Optimization.quadError_eq_euclideanLin_inv_quadGrad_of_posDef`,
  `Optimization.quadExactStepsize`, `Optimization.quadExactStepsize_of_ne_zero`,
  `Optimization.quadExactStepsize_eq_div`, `Optimization.quadExactStepsize_smul`,
  `Optimization.quadExactStepsize_of_eigenvector`.
- **Calculus gradient, strict convexity, global minimizer & exact line search**:
  `Optimization.hasGradientAt_quadSteepestObj`,
  `Optimization.hasGradientAt_quadSteepestObj_of_posDef`,
  `Optimization.gradient_quadSteepestObj`, `Optimization.quadSteepestObj_sub_eq_of_isSymm`,
  `Optimization.quadSteepestObj_add_eq_of_isSymm`,
  `Optimization.strictConvexOn_quadSteepestObj_of_posDef`,
  `Optimization.quadSteepestObj_quadMinimizer_of_posDef`,
  `Optimization.quadSteepestObj_quadMinimizer_eq_neg_half_inner`,
  `Optimization.quadSteepestObj_sub_quadMinimizer_of_posDef`,
  `Optimization.isMinOn_quadSteepestObj_quadMinimizer`,
  `Optimization.quadSteepestObj_le_quadMinimizer_iff`,
  `Optimization.quadSteepestObj_quadMinimizer_lt_of_ne`,
  `Optimization.isMinOn_univ_quadSteepestObj_iff`, `Optimization.quadExactStepsize_pos`,
  `Optimization.quadExactStepsize_nonneg`, `Optimization.quadExactStepsize_pos_iff`,
  `Optimization.quadExactStepsize_eq_zero_iff`,
  `Optimization.quadExactStepsize_mem_Icc_of_rayleigh_bounds`,
  `Optimization.descentLineObj_quadSteepestObj_eq_of_isSymm`,
  `Optimization.descentLineObj_quadSteepestObj_sub_quadExactStepsize`,
  `Optimization.quadSteepestObj_steepestDescentStep_quadExactStepsize`,
  `Optimization.quadSteepestObj_steepestDescentStep_quadExactStepsize_of_ne_zero`,
  `Optimization.quadSteepestObj_steepestDescentStep_quadExactStepsize_lt`,
  `Optimization.descentLineObj_quadSteepestObj_gt_of_ne`,
  `Optimization.isExactLineSearchStep_quadExactStepsize`,
  `Optimization.isPositiveExactLineSearchStep_quadExactStepsize`,
  `Optimization.isExactLineSearchStep_quadSteepestObj_iff`,
  `Optimization.existsUnique_isExactLineSearchStep_quadSteepestObj`,
  `Optimization.isPositiveExactLineSearchStep_quadSteepestObj_iff`,
  `Optimization.inner_quadGrad_steepestDescentStep_quadExactStepsize`.
- **Cyclic steepest descent, operator-power cycle blocks & termination**:
  `Optimization.cyclicSteepestDescent`, `Optimization.csdGrad`, `Optimization.csdError`,
  `Optimization.csdStepsize`, `Optimization.cyclicSteepestDescent_succ`,
  `Optimization.cyclicSteepestDescent_succ_sub`, `Optimization.csdStepsize_mul_left`,
  `Optimization.csdStepsize_cycle_offset`, `Optimization.cyclicSteepestDescent_cycle_step`,
  `Optimization.csdGrad_succ`, `Optimization.csdGrad_cycle_step`,
  `Optimization.csdGrad_diagonal_succ_ofLp`, `Optimization.csdGrad_eq_euclideanLin_csdError`,
  `Optimization.csdError_eq_euclideanLin_inv_csdGrad`, `Optimization.csdError_succ`,
  `Optimization.csdGrad_cycle_pow`, `Optimization.csdError_cycle_pow`,
  `Optimization.cyclicSteepestDescent_cycle_eq_add_pow_error`,
  `Optimization.cyclicSteepestDescent_cycle_eq_sub_sum_pow_grad`,
  `Optimization.csdGrad_mul_succ`, `Optimization.csdError_mul_succ`,
  `Optimization.cyclicSteepestDescent_eq_of_csdGrad_eq_zero`,
  `Optimization.csdGrad_eq_zero_of_le`, `Optimization.quadExactStepsize_csdGrad_eq_zero_of_le`,
  `Optimization.cyclicSteepestDescent_eq_quadMinimizer_of_csdGrad_eq_zero`,
  `Optimization.csdError_eq_zero_of_csdGrad_eq_zero`,
  `Optimization.csdGrad_cycle_succ_eq_zero_of_eigenvector`,
  `Optimization.csdGrad_one_eq_zero_of_eigenvector`,
  `Optimization.csdGrad_eq_zero_of_eigenvector`,
  `Optimization.cyclicSteepestDescent_eq_quadMinimizer_of_eigenvector`,
  `Optimization.csdError_eq_zero_of_eigenvector`,
  `Optimization.euclideanLin_apply_of_unique`, `Optimization.csdGrad_eq_zero_of_unique`,
  `Optimization.cyclicSteepestDescent_eq_quadMinimizer_of_unique`,
  `Optimization.csdError_eq_zero_of_unique`, `Optimization.csdGrad_eq_zero_of_subsingleton`.

## References

* Yu Li, Qihang Wang, *Counterexamples to $R$-superlinear convergence of cyclic steepest
  descent*, arXiv:2610.00939 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Matrix.PosDef

/-- Every real positive-definite matrix is symmetric (`Aᵀ = A`). -/
theorem isSymm_real {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.PosDef) : A.IsSymm :=
  hA.isHermitian.isSymm

end Matrix.PosDef

namespace Optimization

section EuclideanMatrixAction

/-! ### Euclidean matrix action and positive-definite bridges -/

variable {ι : Type*} [Fintype ι]

/-- Linear endomorphism `x ↦ WithLp.toLp 2 (A.mulVec x.ofLp)` induced by a real matrix
`A : Matrix ι ι ℝ` on the genuine $\ell_2$ space `EuclideanSpace ℝ ι`, requiring no
`[DecidableEq ι]`. -/
noncomputable def euclideanLin (A : Matrix ι ι ℝ) :
    EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (A.mulVec x.ofLp)
  map_add' x y := by ext i; simp [Matrix.mulVec_add]
  map_smul' r x := by ext i; simp [Matrix.mulVec_smul]

theorem euclideanLin_def (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanLin A x = WithLp.toLp 2 (A.mulVec x.ofLp) := rfl

@[simp, grind =]
theorem euclideanLin_ofLp (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    (euclideanLin A x).ofLp = A.mulVec x.ofLp := rfl

/-- Coordinatewise evaluation of `euclideanLin A x`. -/
theorem euclideanLin_apply_coord (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    (euclideanLin A x).ofLp i = (A.mulVec x.ofLp) i := rfl

@[simp, grind =]
theorem euclideanLin_zero : euclideanLin (0 : Matrix ι ι ℝ) = 0 := by ext x i; simp

@[simp, grind =]
theorem euclideanLin_one [DecidableEq ι] :
    euclideanLin (1 : Matrix ι ι ℝ) = LinearMap.id := by ext x i; simp

/-- Additivity of `euclideanLin` in the matrix argument. -/
theorem euclideanLin_add (A B : Matrix ι ι ℝ) :
    euclideanLin (A + B) = euclideanLin A + euclideanLin B := by ext x i; simp [Matrix.add_mulVec]

/-- Subtraction compatibility of `euclideanLin` in the matrix argument. -/
theorem euclideanLin_sub (A B : Matrix ι ι ℝ) :
    euclideanLin (A - B) = euclideanLin A - euclideanLin B := by ext x i; simp [Matrix.sub_mulVec]

/-- Real scalar-multiplication compatibility of `euclideanLin` in the matrix argument. -/
theorem euclideanLin_smul (r : ℝ) (A : Matrix ι ι ℝ) :
    euclideanLin (r • A) = r • euclideanLin A := by ext x i; simp [Matrix.smul_mulVec]

/-- Matrix multiplication corresponds to composition of `euclideanLin`. -/
theorem euclideanLin_mul (A B : Matrix ι ι ℝ) :
    euclideanLin (A * B) = (euclideanLin A).comp (euclideanLin B) := by
  ext x i; simp [Matrix.mulVec_mulVec]

/-- Pointwise composition formula for `euclideanLin (A * B)`. -/
theorem euclideanLin_mul_apply (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanLin (A * B) x = euclideanLin A (euclideanLin B x) := by
  rw [euclideanLin_mul, LinearMap.comp_apply]

/-- Coordinatewise action of a diagonal matrix under `euclideanLin`. -/
theorem euclideanLin_diagonal [DecidableEq ι] (d : ι → ℝ) (x : EuclideanSpace ℝ ι) (i : ι) :
    (euclideanLin (Matrix.diagonal d) x).ofLp i = d i * x.ofLp i := by
  rw [euclideanLin_ofLp, Matrix.mulVec_diagonal]

/-- Agreement of `euclideanLin` with Mathlib's `Matrix.toEuclideanLin` under `[DecidableEq ι]`. -/
theorem euclideanLin_eq_toEuclideanLin [DecidableEq ι] (A : Matrix ι ι ℝ) :
    euclideanLin A = Matrix.toEuclideanLin A := by ext x i; simp [Matrix.toLpLin_apply]

/-- The Euclidean inner product on `EuclideanSpace ℝ ι` equals `dotProduct` on `.ofLp`. -/
theorem inner_eq_dotProduct_ofLp (x y : EuclideanSpace ℝ ι) :
    inner ℝ x y = dotProduct x.ofLp y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

/-- Right-hand inner product with `euclideanLin A y` as a coordinate dot product. -/
theorem inner_euclideanLin_right (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (euclideanLin A y) = dotProduct x.ofLp (A.mulVec y.ofLp) := by
  rw [inner_eq_dotProduct_ofLp, euclideanLin_ofLp]

/-- Left-hand inner product with `euclideanLin A x` as a coordinate dot product. -/
theorem inner_euclideanLin_left (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    inner ℝ (euclideanLin A x) y = dotProduct (A.mulVec x.ofLp) y.ofLp := by
  rw [inner_eq_dotProduct_ofLp, euclideanLin_ofLp]

/-- Self-adjointness of `euclideanLin A` with respect to the Euclidean inner product when
`A.IsSymm`. -/
theorem inner_euclideanLin_symm {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (euclideanLin A y) = inner ℝ (euclideanLin A x) y := by
  rw [inner_euclideanLin_right, inner_euclideanLin_left, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, hA.eq]

/-- Self-adjointness of `euclideanLin A` when `A.IsHermitian`. -/
theorem inner_euclideanLin_symm_of_isHermitian {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (euclideanLin A y) = inner ℝ (euclideanLin A x) y :=
  inner_euclideanLin_symm hA.isSymm x y

/-- Self-adjointness of `euclideanLin A` when `A.PosDef`. -/
theorem inner_euclideanLin_symm_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x y : EuclideanSpace ℝ ι) :
    inner ℝ x (euclideanLin A y) = inner ℝ (euclideanLin A x) y :=
  inner_euclideanLin_symm hA.isSymm_real x y

/-- Explicit coordinate sum for the Rayleigh quadratic form of a diagonal matrix. -/
theorem inner_euclideanLin_diagonal [DecidableEq ι] (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    inner ℝ x (euclideanLin (Matrix.diagonal d) x) = ∑ i : ι, d i * (x.ofLp i) ^ 2 := by
  rw [inner_euclideanLin_right]
  simp only [Matrix.mulVec_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Nonnegativity of the quadratic form `inner ℝ x (euclideanLin A x)` for `A.PosSemidef`. -/
theorem inner_euclideanLin_nonneg_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    0 ≤ inner ℝ x (euclideanLin A x) := by
  rw [inner_euclideanLin_right]
  simpa using hA.dotProduct_mulVec_nonneg x.ofLp

/-- Strict positivity of `inner ℝ x (euclideanLin A x)` for `A.PosDef` and `x ≠ 0`. -/
theorem inner_euclideanLin_pos_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < inner ℝ x (euclideanLin A x) := by
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  rw [inner_euclideanLin_right]
  simpa using hA.dotProduct_mulVec_pos hx'

/-- Nonnegativity of `inner ℝ x (euclideanLin A x)` for `A.PosDef`. -/
theorem inner_euclideanLin_nonneg_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ ι) : 0 ≤ inner ℝ x (euclideanLin A x) :=
  inner_euclideanLin_nonneg_of_posSemidef hA.posSemidef x

/-- Under `A.PosDef`, `inner ℝ x (euclideanLin A x) = 0` holds if and only if `x = 0`. -/
theorem inner_euclideanLin_eq_zero_iff_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ ι} : inner ℝ x (euclideanLin A x) = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun hx ↦ by simp [hx]⟩
  by_contra hx
  exact (inner_euclideanLin_pos_of_posDef hA hx).ne' h

/-- Injectivity of `euclideanLin A` for `A.PosDef`. -/
theorem euclideanLin_injective_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    Function.Injective (euclideanLin A) := by
  intro x y hxy
  exact WithLp.ofLp_injective 2 (hA.mulVec_injective (congr_arg WithLp.ofLp hxy))

/-- Under `A.PosDef`, `euclideanLin A x = 0` holds if and only if `x = 0`. -/
theorem euclideanLin_eq_zero_iff_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ ι} : euclideanLin A x = 0 ↔ x = 0 :=
  ⟨fun h ↦ euclideanLin_injective_of_posDef hA (by simpa using h), fun hx ↦ by simp [hx]⟩

/-- Every real positive-definite matrix has unit determinant. -/
theorem isUnit_det_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) : IsUnit A.det :=
  hA.det_pos.ne'.isUnit

/-- Left-inverse action `euclideanLin A⁻¹ (euclideanLin A x) = x` for `A.PosDef`. -/
theorem euclideanLin_inv_euclideanLin_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ ι) :
    euclideanLin A⁻¹ (euclideanLin A x) = x := by
  rw [← euclideanLin_mul_apply, Matrix.nonsing_inv_mul A (isUnit_det_of_posDef hA),
    euclideanLin_one, LinearMap.id_apply]

/-- Right-inverse action `euclideanLin A (euclideanLin A⁻¹ x) = x` for `A.PosDef`. -/
theorem euclideanLin_euclideanLin_inv_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (x : EuclideanSpace ℝ ι) :
    euclideanLin A (euclideanLin A⁻¹ x) = x := by
  rw [← euclideanLin_mul_apply, Matrix.mul_nonsing_inv A (isUnit_det_of_posDef hA),
    euclideanLin_one, LinearMap.id_apply]

/-- Action of `euclideanLin A⁻¹` on an eigenvector of `euclideanLin A` with nonzero eigenvalue. -/
theorem euclideanLin_inv_of_eigenvector [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {u : EuclideanSpace ℝ ι} {lam : ℝ} (hlam : lam ≠ 0)
    (heig : euclideanLin A u = lam • u) :
    euclideanLin A⁻¹ u = lam⁻¹ • u := by
  have hu : euclideanLin A (lam⁻¹ • u) = u := by
    rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  calc
    euclideanLin A⁻¹ u = euclideanLin A⁻¹ (euclideanLin A (lam⁻¹ • u)) := by rw [hu]
    _ = lam⁻¹ • u := euclideanLin_inv_euclideanLin_of_posDef hA (lam⁻¹ • u)

end EuclideanMatrixAction

section QuadraticObjective

/-! ### Quadratic steepest-descent objective, gradient, minimizer, error, and exact stepsize -/

variable {ι : Type*} [Fintype ι]

/-- Quadratic objective $q(x) = \frac{1}{2}\langle x, Ax\rangle - \langle c, x\rangle$ on
`EuclideanSpace ℝ ι`. -/
noncomputable def quadSteepestObj (A : Matrix ι ι ℝ) (c x : EuclideanSpace ℝ ι) : ℝ :=
  (1 / 2 : ℝ) * inner ℝ x (euclideanLin A x) - inner ℝ c x

theorem quadSteepestObj_def (A : Matrix ι ι ℝ) (c x : EuclideanSpace ℝ ι) :
    quadSteepestObj A c x = (1 / 2 : ℝ) * inner ℝ x (euclideanLin A x) - inner ℝ c x := rfl

@[simp, grind =] theorem quadSteepestObj_zero (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) :
    quadSteepestObj A c 0 = 0 := by simp [quadSteepestObj_def]

@[simp, grind =] theorem quadSteepestObj_zero_matrix (c x : EuclideanSpace ℝ ι) :
    quadSteepestObj 0 c x = -inner ℝ c x := by simp [quadSteepestObj_def]

@[simp, grind =] theorem quadSteepestObj_zero_rhs (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadSteepestObj A 0 x = (1 / 2 : ℝ) * inner ℝ x (euclideanLin A x) := by
  simp [quadSteepestObj_def]

/-- Algebraic gradient $g(x) = Ax - c$ of `quadSteepestObj A c` when `A` is symmetric. -/
noncomputable def quadGrad (A : Matrix ι ι ℝ) (c x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  euclideanLin A x - c

theorem quadGrad_def (A : Matrix ι ι ℝ) (c x : EuclideanSpace ℝ ι) :
    quadGrad A c x = euclideanLin A x - c := rfl

@[simp, grind =] theorem quadGrad_zero (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) :
    quadGrad A c 0 = -c := by simp [quadGrad_def]

@[simp, grind =] theorem quadGrad_zero_rhs (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadGrad A 0 x = euclideanLin A x := by simp [quadGrad_def]

@[simp, grind =] theorem quadGrad_zero_matrix (c x : EuclideanSpace ℝ ι) :
    quadGrad 0 c x = -c := by simp [quadGrad_def]

/-- Exact affine update law `quadGrad A c (x - α • g) = quadGrad A c x - α • euclideanLin A g`
for the gradient under any linear step `x - α • g`. -/
theorem quadGrad_sub_smul (A : Matrix ι ι ℝ) (c x g : EuclideanSpace ℝ ι) (α : ℝ) :
    quadGrad A c (x - α • g) = quadGrad A c x - α • euclideanLin A g := by
  rw [quadGrad_def, quadGrad_def, map_sub, map_smul]; abel

/-- Gradient update formula along `steepestDescentStep x g α`. -/
theorem quadGrad_steepestDescentStep (A : Matrix ι ι ℝ) (c x g : EuclideanSpace ℝ ι) (α : ℝ) :
    quadGrad A c (steepestDescentStep x g α) = quadGrad A c x - α • euclideanLin A g := by
  rw [steepestDescentStep_def, quadGrad_sub_smul]

/-- Candidate global minimizer $x_* = A^{-1}c$ of `quadSteepestObj A c`. -/
noncomputable def quadMinimizer [DecidableEq ι] (A : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  euclideanLin A⁻¹ c

theorem quadMinimizer_def [DecidableEq ι] (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) :
    quadMinimizer A c = euclideanLin A⁻¹ c := rfl

@[simp, grind =] theorem quadMinimizer_zero_rhs [DecidableEq ι] (A : Matrix ι ι ℝ) :
    quadMinimizer A 0 = 0 := by simp [quadMinimizer_def]

/-- Under `A.PosDef`, `euclideanLin A (quadMinimizer A c) = c`. -/
theorem euclideanLin_quadMinimizer_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (c : EuclideanSpace ℝ ι) :
    euclideanLin A (quadMinimizer A c) = c :=
  euclideanLin_euclideanLin_inv_of_posDef hA c

/-- Stationarity `quadGrad A c (quadMinimizer A c) = 0` under `A.PosDef`. -/
theorem quadGrad_quadMinimizer_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (c : EuclideanSpace ℝ ι) :
    quadGrad A c (quadMinimizer A c) = 0 := by
  rw [quadGrad_def, euclideanLin_quadMinimizer_of_posDef hA, sub_self]

/-- Under `A.PosDef`, `quadGrad A c x = 0` holds if and only if `x = quadMinimizer A c`. -/
theorem quadGrad_eq_zero_iff_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c x : EuclideanSpace ℝ ι} : quadGrad A c x = 0 ↔ x = quadMinimizer A c := by
  rw [quadGrad_def, sub_eq_zero]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, euclideanLin_quadMinimizer_of_posDef hA]⟩
  calc
    x = euclideanLin A⁻¹ (euclideanLin A x) := (euclideanLin_inv_euclideanLin_of_posDef hA x).symm
    _ = quadMinimizer A c := by rw [h, quadMinimizer_def]

/-- Error vector $e(x) = x - x_*$ relative to `quadMinimizer A c`. -/
noncomputable def quadError [DecidableEq ι] (A : Matrix ι ι ℝ)
    (c x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  x - quadMinimizer A c

theorem quadError_def [DecidableEq ι] (A : Matrix ι ι ℝ) (c x : EuclideanSpace ℝ ι) :
    quadError A c x = x - quadMinimizer A c := rfl

@[simp, grind =] theorem quadError_zero_rhs [DecidableEq ι] (A : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : quadError A 0 x = x := by simp [quadError_def]

@[simp, grind =] theorem quadError_quadMinimizer [DecidableEq ι] (A : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) : quadError A c (quadMinimizer A c) = 0 := by simp [quadError_def]

@[simp, grind =] theorem quadError_eq_zero_iff [DecidableEq ι] {A : Matrix ι ι ℝ}
    {c x : EuclideanSpace ℝ ι} : quadError A c x = 0 ↔ x = quadMinimizer A c := sub_eq_zero

/-- Shift law for `quadError` under any linear step `x - α • g`. -/
theorem quadError_sub_smul [DecidableEq ι] (A : Matrix ι ι ℝ) (c x g : EuclideanSpace ℝ ι)
    (α : ℝ) : quadError A c (x - α • g) = quadError A c x - α • g := by
  rw [quadError_def, quadError_def]; abel

/-- Gradient-error relation $g = Ae$ under `A.PosDef`. -/
theorem quadGrad_eq_euclideanLin_quadError_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (c x : EuclideanSpace ℝ ι) :
    quadGrad A c x = euclideanLin A (quadError A c x) := by
  rw [quadError_def, map_sub, euclideanLin_quadMinimizer_of_posDef hA, quadGrad_def]

/-- Error-gradient relation $e = A^{-1}g$ under `A.PosDef`. -/
theorem quadError_eq_euclideanLin_inv_quadGrad_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (c x : EuclideanSpace ℝ ι) :
    quadError A c x = euclideanLin A⁻¹ (quadGrad A c x) := by
  rw [quadGrad_eq_euclideanLin_quadError_of_posDef hA,
    euclideanLin_inv_euclideanLin_of_posDef hA]

/-- Exact steepest-descent stepsize $\alpha^{\mathrm{SD}}(g) = \langle g, g\rangle /
\langle g, Ag\rangle$ for nonzero `g`, and `0` at `g = 0`. -/
noncomputable def quadExactStepsize (A : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) : ℝ :=
  if g = 0 then 0 else inner ℝ g g / inner ℝ g (euclideanLin A g)

theorem quadExactStepsize_def (A : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    quadExactStepsize A g =
      if g = 0 then 0 else inner ℝ g g / inner ℝ g (euclideanLin A g) := rfl

@[simp, grind =] theorem quadExactStepsize_zero (A : Matrix ι ι ℝ) : quadExactStepsize A 0 = 0 := by
  simp [quadExactStepsize_def]

/-- Formula for `quadExactStepsize A g` whenever `g ≠ 0`. -/
theorem quadExactStepsize_of_ne_zero (A : Matrix ι ι ℝ) {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) :
    quadExactStepsize A g = inner ℝ g g / inner ℝ g (euclideanLin A g) := by
  simp [quadExactStepsize_def, hg]

/-- Unconditional quotient expression for `quadExactStepsize A g`. -/
theorem quadExactStepsize_eq_div (A : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    quadExactStepsize A g = inner ℝ g g / inner ℝ g (euclideanLin A g) := by
  by_cases hg : g = 0
  · subst hg; simp
  · exact quadExactStepsize_of_ne_zero A hg

@[simp, grind =]
theorem quadExactStepsize_neg (A : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι) :
    quadExactStepsize A (-g) = quadExactStepsize A g := by simp [quadExactStepsize_eq_div]

/-- Nonzero scalar scale invariance `quadExactStepsize A (c • g) = quadExactStepsize A g`. -/
theorem quadExactStepsize_smul {A : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι} {c : ℝ}
    (hc : c ≠ 0) :
    quadExactStepsize A (c • g) = quadExactStepsize A g := by
  have hc2 : c * c ≠ 0 := mul_ne_zero hc hc
  rw [quadExactStepsize_eq_div, quadExactStepsize_eq_div, map_smul, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_left, real_inner_smul_right]
  rw [show c * (c * inner ℝ g g) = (c * c) * inner ℝ g g by ring,
    show c * (c * inner ℝ g (euclideanLin A g)) = (c * c) * inner ℝ g (euclideanLin A g) by ring,
    mul_div_mul_left _ _ hc2]

/-- Exact stepsize `1 / lam` along any nonzero eigenvector of `euclideanLin A` with nonzero
eigenvalue `lam`. -/
theorem quadExactStepsize_of_eigenvector {A : Matrix ι ι ℝ} {g : EuclideanSpace ℝ ι}
    {lam : ℝ} (hg : g ≠ 0) (hlam : lam ≠ 0) (heig : euclideanLin A g = lam • g) :
    quadExactStepsize A g = 1 / lam := by
  have hgg : inner ℝ g g ≠ 0 := inner_self_ne_zero.mpr hg
  rw [quadExactStepsize_of_ne_zero A hg, heig, real_inner_smul_right]
  field_simp [hgg, hlam]

end QuadraticObjective

section CalculusAndLineSearch

/-! ### Calculus gradient, global minimizer uniqueness, and exact line-search optimality -/

variable {ι : Type*} [Fintype ι]

/-- Hilbert-space Fréchet gradient of `quadSteepestObj A c` at `x` for any symmetric matrix `A`. -/
theorem hasGradientAt_quadSteepestObj {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (c x : EuclideanSpace ℝ ι) :
    HasGradientAt (quadSteepestObj A c) (quadGrad A c x) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := (euclideanLin A).toContinuousLinearMap
  have hid : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := hasFDerivAt_id x
  have hL : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ euclideanLin A y) L x := L.hasFDerivAt
  have hquad : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦
        (1 / 2 : ℝ) * inner ℝ y (euclideanLin A y))
      ((1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, euclideanLin A x)).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)).prod L))) x :=
    (hid.inner ℝ hL).const_mul (1 / 2 : ℝ)
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ inner ℝ c y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) c) x :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι) c).hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hquad.sub hlin).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, quadGrad_def, inner_sub_left, L,
    LinearMap.coe_toContinuousLinearMap', smul_eq_mul]
  have hsym := inner_euclideanLin_symm hA x v
  have hcomm : inner ℝ v (euclideanLin A x) = inner ℝ (euclideanLin A x) v :=
    real_inner_comm (euclideanLin A x) v
  linarith

/-- Hilbert-space gradient of `quadSteepestObj A c` at `x` under `A.PosDef`. -/
theorem hasGradientAt_quadSteepestObj_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c x : EuclideanSpace ℝ ι) :
    HasGradientAt (quadSteepestObj A c) (quadGrad A c x) x :=
  hasGradientAt_quadSteepestObj hA.isSymm_real c x

/-- Equality `gradient (quadSteepestObj A c) x = quadGrad A c x` for symmetric `A`. -/
theorem gradient_quadSteepestObj {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (c x : EuclideanSpace ℝ ι) :
    gradient (quadSteepestObj A c) x = quadGrad A c x :=
  (hasGradientAt_quadSteepestObj hA c x).gradient

/-- Exact second-order Taylor expansion of `quadSteepestObj A c` for any symmetric matrix `A`. -/
theorem quadSteepestObj_sub_eq_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (c x y : EuclideanSpace ℝ ι) :
    quadSteepestObj A c y - quadSteepestObj A c x =
      inner ℝ (quadGrad A c x) (y - x) +
        (1 / 2 : ℝ) * inner ℝ (y - x) (euclideanLin A (y - x)) := by
  have hsym := inner_euclideanLin_symm hA x y
  have hcomm_yx : inner ℝ y (euclideanLin A x) = inner ℝ (euclideanLin A x) y :=
    real_inner_comm (euclideanLin A x) y
  have hcomm_xx : inner ℝ (euclideanLin A x) x = inner ℝ x (euclideanLin A x) :=
    real_inner_comm x (euclideanLin A x)
  simp only [quadSteepestObj_def, quadGrad_def, map_sub, inner_sub_left, inner_sub_right]
  linarith

/-- Additive second-order Taylor expansion $q(x + h) = q(x) + \langle Ax - c, h\rangle +
\frac{1}{2}\langle h, Ah\rangle$ for any symmetric matrix `A`. -/
theorem quadSteepestObj_add_eq_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (c x h : EuclideanSpace ℝ ι) :
    quadSteepestObj A c (x + h) =
      quadSteepestObj A c x + inner ℝ (quadGrad A c x) h +
        (1 / 2 : ℝ) * inner ℝ h (euclideanLin A h) := by
  have hsub := quadSteepestObj_sub_eq_of_isSymm hA c x (x + h)
  rw [add_sub_cancel_left] at hsub
  linarith

/-- Strict convexity of `quadSteepestObj A c` on `Set.univ` whenever `A.PosDef`. -/
theorem strictConvexOn_quadSteepestObj_of_posDef {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ ι) :
    StrictConvexOn ℝ Set.univ (quadSteepestObj A c) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  set z : EuclideanSpace ℝ ι := a • x + b • y
  set d : EuclideanSpace ℝ ι := y - x
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hxz : x - z = -(b • d) := by
    calc
      x - z = (1 : ℝ) • x - (a • x + b • y) := by simp [z]
      _ = (a + b) • x - (a • x + b • y) := by rw [hab]
      _ = -(b • (y - x)) := by rw [add_smul, smul_sub]; abel
  have hyz : y - z = a • d := by
    calc
      y - z = (1 : ℝ) • y - (a • x + b • y) := by simp [z]
      _ = (a + b) • y - (a • x + b • y) := by rw [hab]
      _ = a • (y - x) := by rw [add_smul, smul_sub]; abel
  have hx := quadSteepestObj_sub_eq_of_isSymm hA.isSymm_real c z x
  have hy := quadSteepestObj_sub_eq_of_isSymm hA.isSymm_real c z y
  rw [hxz, map_neg, map_smul, inner_neg_right, real_inner_smul_right,
    inner_neg_left, inner_neg_right, real_inner_smul_left, real_inner_smul_right] at hx
  rw [hyz, map_smul, real_inner_smul_right, real_inner_smul_left,
    real_inner_smul_right] at hy
  have hcomb : a * quadSteepestObj A c x + b * quadSteepestObj A c y -
      quadSteepestObj A c z =
      (1 / 2 : ℝ) * a * b * inner ℝ d (euclideanLin A d) := by
    calc
      a * quadSteepestObj A c x + b * quadSteepestObj A c y - quadSteepestObj A c z
          = a * quadSteepestObj A c x + b * quadSteepestObj A c y -
              (a + b) * quadSteepestObj A c z := by rw [hab, one_mul]
      _ = a * (quadSteepestObj A c x - quadSteepestObj A c z) +
            b * (quadSteepestObj A c y - quadSteepestObj A c z) := by ring
      _ = (1 / 2 : ℝ) * a * b * (a + b) * inner ℝ d (euclideanLin A d) := by rw [hx, hy]; ring
      _ = (1 / 2 : ℝ) * a * b * inner ℝ d (euclideanLin A d) := by rw [hab]; ring
  have hpos : 0 < (1 / 2 : ℝ) * a * b * inner ℝ d (euclideanLin A d) :=
    mul_pos (mul_pos (mul_pos (by norm_num) ha) hb)
      (inner_euclideanLin_pos_of_posDef hA hd)
  simp only [smul_eq_mul]
  linarith

/-- Optimal objective value $q(x_*) = -\frac{1}{2}\langle c, A^{-1}c\rangle$ at `quadMinimizer A c`
under `A.PosDef`. -/
theorem quadSteepestObj_quadMinimizer_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (c : EuclideanSpace ℝ ι) :
    quadSteepestObj A c (quadMinimizer A c) =
      -(1 / 2 : ℝ) * inner ℝ c (euclideanLin A⁻¹ c) := by
  rw [quadSteepestObj_def, euclideanLin_quadMinimizer_of_posDef hA,
    real_inner_comm c (quadMinimizer A c), quadMinimizer_def]
  ring

/-- Optimal objective value $q(x_*) = -\frac{1}{2}\langle x_*, Ax_*\rangle$ at `quadMinimizer A c`
under `A.PosDef`. -/
theorem quadSteepestObj_quadMinimizer_eq_neg_half_inner [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (c : EuclideanSpace ℝ ι) :
    quadSteepestObj A c (quadMinimizer A c) =
      -(1 / 2 : ℝ) * inner ℝ (quadMinimizer A c) (euclideanLin A (quadMinimizer A c)) := by
  rw [quadSteepestObj_def, euclideanLin_quadMinimizer_of_posDef hA,
    real_inner_comm (quadMinimizer A c) c]
  ring

/-- Exact quadratic growth of `quadSteepestObj A c` around `quadMinimizer A c` under `A.PosDef`. -/
theorem quadSteepestObj_sub_quadMinimizer_of_posDef [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (c x : EuclideanSpace ℝ ι) :
    quadSteepestObj A c x - quadSteepestObj A c (quadMinimizer A c) =
      (1 / 2 : ℝ) * inner ℝ (quadError A c x) (euclideanLin A (quadError A c x)) := by
  rw [quadSteepestObj_sub_eq_of_isSymm hA.isSymm_real c (quadMinimizer A c) x,
    quadGrad_quadMinimizer_of_posDef hA, inner_zero_left, zero_add, quadError_def]

/-- Global minimization of `quadSteepestObj A c` on `Set.univ` at `quadMinimizer A c`. -/
theorem isMinOn_quadSteepestObj_quadMinimizer [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (c : EuclideanSpace ℝ ι) :
    IsMinOn (quadSteepestObj A c) Set.univ (quadMinimizer A c) := by
  rw [isMinOn_iff]
  intro x _
  have h := quadSteepestObj_sub_quadMinimizer_of_posDef hA c x
  have hnn := inner_euclideanLin_nonneg_of_posDef hA (quadError A c x)
  linarith

/-- Strict uniqueness of the global minimizer of `quadSteepestObj A c` under `A.PosDef`. -/
theorem quadSteepestObj_le_quadMinimizer_iff [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {c x : EuclideanSpace ℝ ι} :
    quadSteepestObj A c x ≤ quadSteepestObj A c (quadMinimizer A c) ↔ x = quadMinimizer A c := by
  refine ⟨fun hle ↦ ?_, fun hx ↦ by rw [hx]⟩
  have hsub := quadSteepestObj_sub_quadMinimizer_of_posDef hA c x
  have hnn := inner_euclideanLin_nonneg_of_posDef hA (quadError A c x)
  have hzero : inner ℝ (quadError A c x) (euclideanLin A (quadError A c x)) = 0 := by linarith
  exact quadError_eq_zero_iff.mp ((inner_euclideanLin_eq_zero_iff_of_posDef hA).mp hzero)

/-- Strict global optimality $q(x_*) < q(x)$ for every $x \ne x_*$ under `A.PosDef`. -/
theorem quadSteepestObj_quadMinimizer_lt_of_ne [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {c x : EuclideanSpace ℝ ι} (hx : x ≠ quadMinimizer A c) :
    quadSteepestObj A c (quadMinimizer A c) < quadSteepestObj A c x :=
  lt_of_le_of_ne (isMinOn_quadSteepestObj_quadMinimizer hA c (Set.mem_univ x))
    fun h ↦ hx ((quadSteepestObj_le_quadMinimizer_iff hA).mp h.symm.le)

/-- Characterization of global minimizers of `quadSteepestObj A c` on `Set.univ` under
`A.PosDef`. -/
theorem isMinOn_univ_quadSteepestObj_iff [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {c x : EuclideanSpace ℝ ι} :
    IsMinOn (quadSteepestObj A c) Set.univ x ↔ x = quadMinimizer A c := by
  refine ⟨fun hmin ↦ (quadSteepestObj_le_quadMinimizer_iff hA).mp (hmin (Set.mem_univ _)),
    fun hx ↦ hx ▸ isMinOn_quadSteepestObj_quadMinimizer hA c⟩

/-- Strict positivity of `quadExactStepsize A g` for `A.PosDef` and `g ≠ 0`. -/
theorem quadExactStepsize_pos {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) :
    0 < quadExactStepsize A g := by
  rw [quadExactStepsize_of_ne_zero A hg]
  exact div_pos (real_inner_self_pos.mpr hg) (inner_euclideanLin_pos_of_posDef hA hg)

/-- Nonnegativity of `quadExactStepsize A g` for `A.PosDef`. -/
theorem quadExactStepsize_nonneg {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (g : EuclideanSpace ℝ ι) :
    0 ≤ quadExactStepsize A g := by
  by_cases hg : g = 0
  · simp [hg]
  · exact (quadExactStepsize_pos hA hg).le

/-- Under `A.PosDef`, `0 < quadExactStepsize A g` holds if and only if `g ≠ 0`. -/
theorem quadExactStepsize_pos_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {g : EuclideanSpace ℝ ι} :
    0 < quadExactStepsize A g ↔ g ≠ 0 :=
  ⟨fun h hg ↦ by simp [hg] at h, quadExactStepsize_pos hA⟩

/-- Under `A.PosDef`, `quadExactStepsize A g = 0` holds if and only if `g = 0`. -/
theorem quadExactStepsize_eq_zero_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {g : EuclideanSpace ℝ ι} :
    quadExactStepsize A g = 0 ↔ g = 0 :=
  ⟨fun h ↦ by by_contra hg; exact (quadExactStepsize_pos hA hg).ne' h,
    fun hg ↦ by simp [hg]⟩

/-- Rayleigh-quotient sandwich bounds: if $\lambda_{\min} \|v\|^2 \le \langle v, Av\rangle \le
\lambda_{\max} \|v\|^2$ with $\lambda_{\min}, \lambda_{\max} > 0$, then
$\lambda_{\max}^{-1} \le \alpha^{\mathrm{SD}}(g) \le \lambda_{\min}^{-1}$ for every $g \ne 0$. -/
theorem quadExactStepsize_mem_Icc_of_rayleigh_bounds {A : Matrix ι ι ℝ}
    {lamMin lamMax : ℝ} (hMin : 0 < lamMin) (hMax : 0 < lamMax)
    (hRay : ∀ v : EuclideanSpace ℝ ι,
      lamMin * ‖v‖ ^ 2 ≤ inner ℝ v (euclideanLin A v) ∧
        inner ℝ v (euclideanLin A v) ≤ lamMax * ‖v‖ ^ 2)
    {g : EuclideanSpace ℝ ι} (hg : g ≠ 0) :
    lamMax⁻¹ ≤ quadExactStepsize A g ∧ quadExactStepsize A g ≤ lamMin⁻¹ := by
  have hgg : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg)
  obtain ⟨hlow, hhigh⟩ := hRay g
  have hq_pos : 0 < inner ℝ g (euclideanLin A g) :=
    lt_of_lt_of_le (mul_pos hMin hgg) hlow
  rw [quadExactStepsize_of_ne_zero A hg, real_inner_self_eq_norm_sq]
  refine ⟨?_, ?_⟩
  · rw [← one_div, div_le_div_iff₀ hMax hq_pos]
    linarith [hhigh]
  · rw [← one_div, div_le_div_iff₀ hq_pos hMin]
    linarith [hlow]

/-- Scalar quadratic expansion of `descentLineObj (quadSteepestObj A c) x d` for symmetric `A`. -/
theorem descentLineObj_quadSteepestObj_eq_of_isSymm {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (c x d : EuclideanSpace ℝ ι) (t : ℝ) :
    descentLineObj (quadSteepestObj A c) x d t =
      (1 / 2 : ℝ) * inner ℝ d (euclideanLin A d) * t ^ 2 -
        inner ℝ (quadGrad A c x) d * t + quadSteepestObj A c x := by
  rw [descentLineObj_def]
  have hsub := quadSteepestObj_sub_eq_of_isSymm hA c x (x - t • d)
  have hdiff : x - t • d - x = -(t • d) := by abel
  rw [hdiff, map_neg, map_smul, inner_neg_right, real_inner_smul_right, inner_neg_left,
    inner_neg_right, real_inner_smul_left, real_inner_smul_right] at hsub
  linarith

/-- Exact completion of the square for `descentLineObj (quadSteepestObj A c) x (quadGrad A c x)`
around `quadExactStepsize A (quadGrad A c x)` under `A.PosDef`. -/
theorem descentLineObj_quadSteepestObj_sub_quadExactStepsize {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c x : EuclideanSpace ℝ ι) (t : ℝ) :
    descentLineObj (quadSteepestObj A c) x (quadGrad A c x) t -
        descentLineObj (quadSteepestObj A c) x (quadGrad A c x)
          (quadExactStepsize A (quadGrad A c x)) =
      (1 / 2 : ℝ) * inner ℝ (quadGrad A c x) (euclideanLin A (quadGrad A c x)) *
        (t - quadExactStepsize A (quadGrad A c x)) ^ 2 := by
  set g := quadGrad A c x
  by_cases hg : g = 0
  · simp [hg]
  · have hq : (inner ℝ g (euclideanLin A g) : ℝ) ≠ 0 :=
      (inner_euclideanLin_pos_of_posDef hA hg).ne'
    rw [descentLineObj_quadSteepestObj_eq_of_isSymm hA.isSymm_real c x g t,
      descentLineObj_quadSteepestObj_eq_of_isSymm hA.isSymm_real c x g (quadExactStepsize A g),
      quadExactStepsize_of_ne_zero A hg]
    field_simp [hq]
    ring

/-- Exact one-step objective value $q(x - \alpha^{\mathrm{SD}} g) = q(x) - \frac{1}{2}
\alpha^{\mathrm{SD}} \|g\|^2$ under `A.PosDef`. -/
theorem quadSteepestObj_steepestDescentStep_quadExactStepsize {A : Matrix ι ι ℝ}
    (hA : A.PosDef) (c x : EuclideanSpace ℝ ι) :
    quadSteepestObj A c
      (steepestDescentStep x (quadGrad A c x) (quadExactStepsize A (quadGrad A c x))) =
      quadSteepestObj A c x -
        (1 / 2 : ℝ) * quadExactStepsize A (quadGrad A c x) * ‖quadGrad A c x‖ ^ 2 := by
  set g := quadGrad A c x
  by_cases hg : g = 0
  · simp [hg]
  · have hq : (inner ℝ g (euclideanLin A g) : ℝ) ≠ 0 :=
      (inner_euclideanLin_pos_of_posDef hA hg).ne'
    have hsub := descentLineObj_quadSteepestObj_sub_quadExactStepsize hA c x 0
    rw [descentLineObj_zero, descentLineObj_eq_apply_steepestDescentStep] at hsub
    have hprod : inner ℝ g (euclideanLin A g) * (0 - quadExactStepsize A g) ^ 2 =
        quadExactStepsize A g * ‖g‖ ^ 2 := by
      rw [quadExactStepsize_of_ne_zero A hg, real_inner_self_eq_norm_sq]
      field_simp [hq]
      ring
    linarith

/-- Explicit Rayleigh-quotient decrease $q(x - \alpha^{\mathrm{SD}} g) = q(x) - \|g\|^4 / (2\langle
g, Ag\rangle)$ when `quadGrad A c x ≠ 0` and `A.PosDef`. -/
theorem quadSteepestObj_steepestDescentStep_quadExactStepsize_of_ne_zero {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {c x : EuclideanSpace ℝ ι} (hg : quadGrad A c x ≠ 0) :
    quadSteepestObj A c
      (steepestDescentStep x (quadGrad A c x) (quadExactStepsize A (quadGrad A c x))) =
      quadSteepestObj A c x -
        ‖quadGrad A c x‖ ^ 4 /
          (2 * inner ℝ (quadGrad A c x) (euclideanLin A (quadGrad A c x))) := by
  rw [quadSteepestObj_steepestDescentStep_quadExactStepsize hA c x,
    quadExactStepsize_of_ne_zero A hg, real_inner_self_eq_norm_sq]
  ring

/-- Strict objective decrease $q(x - \alpha^{\mathrm{SD}} g) < q(x)$ whenever
`quadGrad A c x ≠ 0` and `A.PosDef`. -/
theorem quadSteepestObj_steepestDescentStep_quadExactStepsize_lt {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {c x : EuclideanSpace ℝ ι} (hg : quadGrad A c x ≠ 0) :
    quadSteepestObj A c
      (steepestDescentStep x (quadGrad A c x) (quadExactStepsize A (quadGrad A c x))) <
      quadSteepestObj A c x := by
  rw [quadSteepestObj_steepestDescentStep_quadExactStepsize hA c x]
  have hpos : 0 < (1 / 2 : ℝ) * quadExactStepsize A (quadGrad A c x) *
      ‖quadGrad A c x‖ ^ 2 :=
    mul_pos (mul_pos (by norm_num) (quadExactStepsize_pos hA hg))
      (sq_pos_of_pos (norm_pos_iff.mpr hg))
  linarith

/-- Strict global line-search optimality $q(x - \alpha_* g) < q(x - t g)$ for every
$t \ne \alpha_*$ whenever `quadGrad A c x ≠ 0` and `A.PosDef`. -/
theorem descentLineObj_quadSteepestObj_gt_of_ne {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c x : EuclideanSpace ℝ ι} (hg : quadGrad A c x ≠ 0)
    {t : ℝ} (ht : t ≠ quadExactStepsize A (quadGrad A c x)) :
    descentLineObj (quadSteepestObj A c) x (quadGrad A c x)
        (quadExactStepsize A (quadGrad A c x)) <
      descentLineObj (quadSteepestObj A c) x (quadGrad A c x) t := by
  have hsq := descentLineObj_quadSteepestObj_sub_quadExactStepsize hA c x t
  have hpos : 0 < (1 / 2 : ℝ) *
      inner ℝ (quadGrad A c x) (euclideanLin A (quadGrad A c x)) *
      (t - quadExactStepsize A (quadGrad A c x)) ^ 2 :=
    mul_pos (mul_pos (by norm_num) (inner_euclideanLin_pos_of_posDef hA hg))
      (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))
  linarith

/-- Global exact line-search optimality of `quadExactStepsize A (quadGrad A c x)` along the
steepest-descent ray of `quadSteepestObj A c` under `A.PosDef`. -/
theorem isExactLineSearchStep_quadExactStepsize {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c x : EuclideanSpace ℝ ι) :
    IsExactLineSearchStep (descentLineObj (quadSteepestObj A c) x (quadGrad A c x))
      (quadExactStepsize A (quadGrad A c x)) := by
  rw [isExactLineSearchStep_iff]
  intro t
  have hsq := descentLineObj_quadSteepestObj_sub_quadExactStepsize hA c x t
  have hnn : 0 ≤ (1 / 2 : ℝ) * inner ℝ (quadGrad A c x) (euclideanLin A (quadGrad A c x)) *
      (t - quadExactStepsize A (quadGrad A c x)) ^ 2 :=
    mul_nonneg
      (mul_nonneg (by norm_num) (inner_euclideanLin_nonneg_of_posDef hA (quadGrad A c x)))
      (sq_nonneg _)
  linarith

/-- Positive-ray exact line-search optimality of `quadExactStepsize A (quadGrad A c x)` whenever
`quadGrad A c x ≠ 0`. -/
theorem isPositiveExactLineSearchStep_quadExactStepsize {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c x : EuclideanSpace ℝ ι} (hg : quadGrad A c x ≠ 0) :
    IsPositiveExactLineSearchStep (descentLineObj (quadSteepestObj A c) x (quadGrad A c x))
      (quadExactStepsize A (quadGrad A c x)) :=
  (isExactLineSearchStep_quadExactStepsize hA c x).isPositiveExactLineSearchStep
    (quadExactStepsize_pos hA hg)

/-- When `quadGrad A c x ≠ 0` and `A.PosDef`, `quadExactStepsize A (quadGrad A c x)` is the unique
global exact line-search stepsize for `descentLineObj (quadSteepestObj A c) x (quadGrad A c x)`. -/
theorem isExactLineSearchStep_quadSteepestObj_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c x : EuclideanSpace ℝ ι} (hg : quadGrad A c x ≠ 0) {α : ℝ} :
    IsExactLineSearchStep (descentLineObj (quadSteepestObj A c) x (quadGrad A c x)) α ↔
      α = quadExactStepsize A (quadGrad A c x) := by
  refine ⟨fun hmin ↦ ?_, fun hα ↦ hα ▸ isExactLineSearchStep_quadExactStepsize hA c x⟩
  have hle := hmin.le (quadExactStepsize A (quadGrad A c x))
  have hsq := descentLineObj_quadSteepestObj_sub_quadExactStepsize hA c x α
  have hq : 0 < (1 / 2 : ℝ) * inner ℝ (quadGrad A c x) (euclideanLin A (quadGrad A c x)) :=
    mul_pos (by norm_num) (inner_euclideanLin_pos_of_posDef hA hg)
  have hprod_nonpos : (1 / 2 : ℝ) * inner ℝ (quadGrad A c x) (euclideanLin A (quadGrad A c x)) *
      (α - quadExactStepsize A (quadGrad A c x)) ^ 2 ≤ 0 := by linarith
  have hsq_zero : (α - quadExactStepsize A (quadGrad A c x)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (α - quadExactStepsize A (quadGrad A c x))]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- Existence and uniqueness of the global exact line-search stepsize whenever
`quadGrad A c x ≠ 0` and `A.PosDef`. -/
theorem existsUnique_isExactLineSearchStep_quadSteepestObj {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c x : EuclideanSpace ℝ ι} (hg : quadGrad A c x ≠ 0) :
    ∃! α : ℝ,
      IsExactLineSearchStep (descentLineObj (quadSteepestObj A c) x (quadGrad A c x)) α := by
  refine ⟨quadExactStepsize A (quadGrad A c x), isExactLineSearchStep_quadExactStepsize hA c x,
    fun α hα ↦ (isExactLineSearchStep_quadSteepestObj_iff hA hg).mp hα⟩

/-- Characterization of positive-ray exact line-search stepsizes whenever `quadGrad A c x ≠ 0` and
`A.PosDef`. -/
theorem isPositiveExactLineSearchStep_quadSteepestObj_iff {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c x : EuclideanSpace ℝ ι} (hg : quadGrad A c x ≠ 0) {α : ℝ} :
    IsPositiveExactLineSearchStep (descentLineObj (quadSteepestObj A c) x (quadGrad A c x)) α ↔
      α = quadExactStepsize A (quadGrad A c x) := by
  refine ⟨fun hmin ↦ ?_, fun hα ↦ hα ▸ isPositiveExactLineSearchStep_quadExactStepsize hA hg⟩
  have hle := hmin.le (quadExactStepsize_pos hA hg)
  have hsq := descentLineObj_quadSteepestObj_sub_quadExactStepsize hA c x α
  have hq : 0 < (1 / 2 : ℝ) * inner ℝ (quadGrad A c x) (euclideanLin A (quadGrad A c x)) :=
    mul_pos (by norm_num) (inner_euclideanLin_pos_of_posDef hA hg)
  have hsq_zero : (α - quadExactStepsize A (quadGrad A c x)) ^ 2 = 0 := by
    nlinarith [sq_nonneg (α - quadExactStepsize A (quadGrad A c x))]
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero)

/-- Consecutive gradient orthogonality $\langle g(x - \alpha^{\mathrm{SD}} g), g\rangle = 0$ for an
exact steepest-descent step under `A.PosDef`. -/
theorem inner_quadGrad_steepestDescentStep_quadExactStepsize {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c x : EuclideanSpace ℝ ι) :
    inner ℝ (quadGrad A c
      (steepestDescentStep x (quadGrad A c x) (quadExactStepsize A (quadGrad A c x))))
      (quadGrad A c x) = 0 := by
  set g := quadGrad A c x
  by_cases hg : g = 0
  · simp [hg]
  · have hq : (inner ℝ g (euclideanLin A g) : ℝ) ≠ 0 :=
      (inner_euclideanLin_pos_of_posDef hA hg).ne'
    rw [quadGrad_steepestDescentStep, inner_sub_left, real_inner_smul_left,
      quadExactStepsize_of_ne_zero A hg, real_inner_comm g (euclideanLin A g),
      div_mul_cancel₀ _ hq, sub_self]

end CalculusAndLineSearch

section CyclicSteepestDescent

/-! ### Cyclic steepest descent (CSD), cycle-block updates, and termination laws -/

variable {ι : Type*} [Fintype ι]

/-- Cyclic steepest-descent (CSD) trajectory on `quadSteepestObj A c` with cycle length `m` from
`x₀`, recomputing `quadExactStepsize` at cycle boundaries `m * (k / m)` and reusing it for `m`
updates. -/
noncomputable def cyclicSteepestDescent (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    (m : ℕ) (x₀ : EuclideanSpace ℝ ι) : ℕ → EuclideanSpace ℝ ι
  | 0 => x₀
  | k + 1 =>
      let xk := cyclicSteepestDescent A c m x₀ k
      let xb := cyclicSteepestDescent A c m x₀ (m * (k / m))
      xk - quadExactStepsize A (quadGrad A c xb) • quadGrad A c xk
  termination_by k => k
  decreasing_by
    · exact Nat.lt_succ_self k
    · exact Nat.lt_succ_of_le (Nat.mul_div_le k m)

/-- Gradient sequence `g_k = quadGrad A c (cyclicSteepestDescent A c m x₀ k)` along CSD. -/
noncomputable def csdGrad (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  quadGrad A c (cyclicSteepestDescent A c m x₀ k)

theorem csdGrad_def (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    csdGrad A c m x₀ k = quadGrad A c (cyclicSteepestDescent A c m x₀ k) := rfl

/-- Error sequence `e_k = quadError A c (cyclicSteepestDescent A c m x₀ k)` along CSD. -/
noncomputable def csdError [DecidableEq ι] (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : EuclideanSpace ℝ ι :=
  quadError A c (cyclicSteepestDescent A c m x₀ k)

theorem csdError_def [DecidableEq ι] (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    csdError A c m x₀ k = quadError A c (cyclicSteepestDescent A c m x₀ k) := rfl

/-- Stepsize `α_k = quadExactStepsize A (csdGrad A c m x₀ (m * (k / m)))` applied at iteration `k`
of CSD. -/
noncomputable def csdStepsize (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) : ℝ :=
  quadExactStepsize A (csdGrad A c m x₀ (m * (k / m)))

theorem csdStepsize_def (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    csdStepsize A c m x₀ k = quadExactStepsize A (csdGrad A c m x₀ (m * (k / m))) := rfl

@[simp, grind =] theorem cyclicSteepestDescent_zero (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    (m : ℕ) (x₀ : EuclideanSpace ℝ ι) : cyclicSteepestDescent A c m x₀ 0 = x₀ := by
  rw [cyclicSteepestDescent]

/-- Explicit subtraction form of the CSD one-step update. -/
theorem cyclicSteepestDescent_succ_sub (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    cyclicSteepestDescent A c m x₀ (k + 1) =
      cyclicSteepestDescent A c m x₀ k - csdStepsize A c m x₀ k • csdGrad A c m x₀ k := by
  conv_lhs => rw [cyclicSteepestDescent]
  rfl

/-- `steepestDescentStep` form of the CSD one-step update. -/
theorem cyclicSteepestDescent_succ (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    cyclicSteepestDescent A c m x₀ (k + 1) =
      steepestDescentStep (cyclicSteepestDescent A c m x₀ k)
        (csdGrad A c m x₀ k) (csdStepsize A c m x₀ k) := by
  rw [cyclicSteepestDescent_succ_sub, steepestDescentStep_def]

@[simp, grind =] theorem csdGrad_zero (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) : csdGrad A c m x₀ 0 = quadGrad A c x₀ := by simp [csdGrad_def]

@[simp, grind =] theorem csdError_zero [DecidableEq ι] (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι)
    (m : ℕ) (x₀ : EuclideanSpace ℝ ι) : csdError A c m x₀ 0 = quadError A c x₀ := by
  simp [csdError_def]

@[simp, grind =] theorem csdStepsize_zero (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) :
    csdStepsize A c m x₀ 0 = quadExactStepsize A (quadGrad A c x₀) := by simp [csdStepsize_def]

/-- At any cycle boundary `m * ℓ`, `csdStepsize` equals the exact steepest-descent stepsize at
`m * ℓ`. -/
theorem csdStepsize_mul_left (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (ℓ : ℕ) :
    csdStepsize A c m x₀ (m * ℓ) = quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) := by
  rw [csdStepsize_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · rw [Nat.mul_div_right ℓ hm]

/-- Within cycle `ℓ` (`0 ≤ i < m`), `csdStepsize` reuses the exact stepsize computed at the cycle
boundary `m * ℓ`. -/
theorem csdStepsize_cycle_offset {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι} {m : ℕ}
    {x₀ : EuclideanSpace ℝ ι} (hm : 0 < m) (ℓ : ℕ) {i : ℕ} (hi : i < m) :
    csdStepsize A c m x₀ (m * ℓ + i) = quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) := by
  rw [csdStepsize_def, Nat.mul_add_div hm, Nat.div_eq_of_lt hi, add_zero]

/-- Exact cycle-block update equation
$x_{m\ell + i + 1} = x_{m\ell + i} - \alpha_{m\ell}^{\mathrm{SD}} g_{m\ell + i}$
for $0 \le i < m$. -/
theorem cyclicSteepestDescent_cycle_step {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι} {m : ℕ}
    {x₀ : EuclideanSpace ℝ ι} (hm : 0 < m) (ℓ : ℕ) {i : ℕ} (hi : i < m) :
    cyclicSteepestDescent A c m x₀ (m * ℓ + i + 1) =
      cyclicSteepestDescent A c m x₀ (m * ℓ + i) -
        quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) • csdGrad A c m x₀ (m * ℓ + i) := by
  rw [cyclicSteepestDescent_succ_sub, csdStepsize_cycle_offset hm ℓ hi]

/-- Gradient recurrence $g_{k+1} = (I - \alpha_k A) g_k$ along CSD. -/
theorem csdGrad_succ (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    csdGrad A c m x₀ (k + 1) =
      csdGrad A c m x₀ k - csdStepsize A c m x₀ k • euclideanLin A (csdGrad A c m x₀ k) := by
  rw [csdGrad_def, cyclicSteepestDescent_succ_sub, quadGrad_sub_smul, ← csdGrad_def]

/-- Cycle-block gradient update equation within cycle `ℓ` (`0 ≤ i < m`). -/
theorem csdGrad_cycle_step {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι} {m : ℕ}
    {x₀ : EuclideanSpace ℝ ι} (hm : 0 < m) (ℓ : ℕ) {i : ℕ} (hi : i < m) :
    csdGrad A c m x₀ (m * ℓ + i + 1) =
      csdGrad A c m x₀ (m * ℓ + i) -
        quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) •
          euclideanLin A (csdGrad A c m x₀ (m * ℓ + i)) := by
  rw [csdGrad_succ, csdStepsize_cycle_offset hm ℓ hi]

/-- Coordinatewise gradient recurrence for diagonal curvature matrices `Matrix.diagonal d`. -/
theorem csdGrad_diagonal_succ_ofLp [DecidableEq ι] (d : ι → ℝ) (c : EuclideanSpace ℝ ι)
    (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) (i : ι) :
    (csdGrad (Matrix.diagonal d) c m x₀ (k + 1)).ofLp i =
      (1 - csdStepsize (Matrix.diagonal d) c m x₀ k * d i) *
        (csdGrad (Matrix.diagonal d) c m x₀ k).ofLp i := by
  rw [csdGrad_succ]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  change (csdGrad (Matrix.diagonal d) c m x₀ k).ofLp i -
      csdStepsize (Matrix.diagonal d) c m x₀ k *
        (euclideanLin (Matrix.diagonal d) (csdGrad (Matrix.diagonal d) c m x₀ k)).ofLp i = _
  rw [euclideanLin_diagonal]
  ring

/-- Gradient-error relation `g_k = A e_k` along CSD under `A.PosDef`. -/
theorem csdGrad_eq_euclideanLin_csdError [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    csdGrad A c m x₀ k = euclideanLin A (csdError A c m x₀ k) :=
  quadGrad_eq_euclideanLin_quadError_of_posDef hA c (cyclicSteepestDescent A c m x₀ k)

/-- Error-gradient relation `e_k = A⁻¹ g_k` along CSD under `A.PosDef`. -/
theorem csdError_eq_euclideanLin_inv_csdGrad [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    csdError A c m x₀ k = euclideanLin A⁻¹ (csdGrad A c m x₀ k) :=
  quadError_eq_euclideanLin_inv_quadGrad_of_posDef hA c (cyclicSteepestDescent A c m x₀ k)

/-- Error recurrence $e_{k+1} = (I - \alpha_k A) e_k$ along CSD under `A.PosDef`. -/
theorem csdError_succ [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) (k : ℕ) :
    csdError A c m x₀ (k + 1) =
      csdError A c m x₀ k - csdStepsize A c m x₀ k • euclideanLin A (csdError A c m x₀ k) := by
  rw [csdError_def, cyclicSteepestDescent_succ_sub, quadError_sub_smul, ← csdError_def,
    csdGrad_eq_euclideanLin_csdError hA]

/-- Intra-cycle polynomial gradient update $g_{m\ell + j} = (I - \alpha_{m\ell}^{\mathrm{SD}} A)^j
g_{m\ell}$ for $0 \le j \le m$. -/
theorem csdGrad_cycle_pow {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι} {m : ℕ}
    {x₀ : EuclideanSpace ℝ ι} (hm : 0 < m) (ℓ : ℕ) {j : ℕ} (hj : j ≤ m) :
    csdGrad A c m x₀ (m * ℓ + j) =
      ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι) -
        quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) • euclideanLin A) ^ j)
        (csdGrad A c m x₀ (m * ℓ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hj_lt : j < m := Nat.lt_of_succ_le hj
      rw [← Nat.add_assoc, csdGrad_cycle_step hm ℓ hj_lt, ih hj_lt.le, pow_succ',
        mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply]

/-- Intra-cycle polynomial error update $e_{m\ell + j} = (I - \alpha_{m\ell}^{\mathrm{SD}} A)^j
e_{m\ell}$ for $0 \le j \le m$ under `A.PosDef`. -/
theorem csdError_cycle_pow [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c : EuclideanSpace ℝ ι} {m : ℕ} {x₀ : EuclideanSpace ℝ ι}
    (hm : 0 < m) (ℓ : ℕ) {j : ℕ} (hj : j ≤ m) :
    csdError A c m x₀ (m * ℓ + j) =
      ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι) -
        quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) • euclideanLin A) ^ j)
        (csdError A c m x₀ (m * ℓ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hj_lt : j < m := Nat.lt_of_succ_le hj
      rw [← Nat.add_assoc, csdError_succ hA, csdStepsize_cycle_offset hm ℓ hj_lt, ih hj_lt.le,
        pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.id_apply,
        LinearMap.smul_apply]

/-- Intra-cycle iterate formula $x_{m\ell + j} = x_* + (I - \alpha_{m\ell}^{\mathrm{SD}} A)^j
e_{m\ell}$ for $0 \le j \le m$ under `A.PosDef`. -/
theorem cyclicSteepestDescent_cycle_eq_add_pow_error [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : A.PosDef) {c : EuclideanSpace ℝ ι} {m : ℕ} {x₀ : EuclideanSpace ℝ ι}
    (hm : 0 < m) (ℓ : ℕ) {j : ℕ} (hj : j ≤ m) :
    cyclicSteepestDescent A c m x₀ (m * ℓ + j) =
      quadMinimizer A c +
        ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι) -
          quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) • euclideanLin A) ^ j)
          (csdError A c m x₀ (m * ℓ)) := by
  rw [← csdError_cycle_pow hA hm ℓ hj, csdError_def, quadError_def, add_sub_cancel]

/-- Intra-cycle cumulative-step formula $x_{m\ell + j} = x_{m\ell} - \alpha_{m\ell}^{\mathrm{SD}}
\sum_{i=0}^{j-1} (I - \alpha_{m\ell}^{\mathrm{SD}} A)^i g_{m\ell}$ for $0 \le j \le m$. -/
theorem cyclicSteepestDescent_cycle_eq_sub_sum_pow_grad {A : Matrix ι ι ℝ}
    {c : EuclideanSpace ℝ ι} {m : ℕ} {x₀ : EuclideanSpace ℝ ι}
    (hm : 0 < m) (ℓ : ℕ) {j : ℕ} (hj : j ≤ m) :
    cyclicSteepestDescent A c m x₀ (m * ℓ + j) =
      cyclicSteepestDescent A c m x₀ (m * ℓ) -
        quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) •
          ∑ i ∈ Finset.range j,
            ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι) -
              quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) • euclideanLin A) ^ i)
              (csdGrad A c m x₀ (m * ℓ)) := by
  induction j with
  | zero => simp
  | succ j ih =>
      have hj_lt : j < m := Nat.lt_of_succ_le hj
      rw [← Nat.add_assoc, cyclicSteepestDescent_cycle_step hm ℓ hj_lt, ih hj_lt.le,
        csdGrad_cycle_pow hm ℓ hj_lt.le, Finset.sum_range_succ, smul_add, sub_add_eq_sub_sub]

/-- Full-cycle gradient transition $g_{m(\ell + 1)} = (I - \alpha_{m\ell}^{\mathrm{SD}} A)^m
g_{m\ell}$. -/
theorem csdGrad_mul_succ {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι} {m : ℕ}
    {x₀ : EuclideanSpace ℝ ι} (hm : 0 < m) (ℓ : ℕ) :
    csdGrad A c m x₀ (m * (ℓ + 1)) =
      ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι) -
        quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) • euclideanLin A) ^ m)
        (csdGrad A c m x₀ (m * ℓ)) := by
  rw [Nat.mul_succ]
  exact csdGrad_cycle_pow hm ℓ le_rfl

/-- Full-cycle error transition $e_{m(\ell + 1)} = (I - \alpha_{m\ell}^{\mathrm{SD}} A)^m
e_{m\ell}$ under `A.PosDef`. -/
theorem csdError_mul_succ [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c : EuclideanSpace ℝ ι} {m : ℕ} {x₀ : EuclideanSpace ℝ ι} (hm : 0 < m) (ℓ : ℕ) :
    csdError A c m x₀ (m * (ℓ + 1)) =
      ((LinearMap.id (R := ℝ) (M := EuclideanSpace ℝ ι) -
        quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) • euclideanLin A) ^ m)
        (csdError A c m x₀ (m * ℓ)) := by
  rw [Nat.mul_succ]
  exact csdError_cycle_pow hA hm ℓ le_rfl

/-- Stationary invariance of CSD: once `csdGrad A c m x₀ k₀ = 0`, all subsequent iterates remain
at `cyclicSteepestDescent A c m x₀ k₀`. -/
theorem cyclicSteepestDescent_eq_of_csdGrad_eq_zero {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι}
    {m : ℕ} {x₀ : EuclideanSpace ℝ ι} {k₀ k : ℕ}
    (h0 : csdGrad A c m x₀ k₀ = 0) (hk : k₀ ≤ k) :
    cyclicSteepestDescent A c m x₀ k = cyclicSteepestDescent A c m x₀ k₀ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => rfl
  | succ d ih =>
      have hgd : csdGrad A c m x₀ (k₀ + d) = 0 := by rw [csdGrad_def, ih, ← csdGrad_def, h0]
      rw [Nat.add_succ, cyclicSteepestDescent_succ_sub, hgd, smul_zero, sub_zero, ih]

/-- Vanishing of `csdGrad` for all `k ≥ k₀` once `csdGrad A c m x₀ k₀ = 0`. -/
theorem csdGrad_eq_zero_of_le {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι} {m : ℕ}
    {x₀ : EuclideanSpace ℝ ι} {k₀ k : ℕ}
    (h0 : csdGrad A c m x₀ k₀ = 0) (hk : k₀ ≤ k) :
    csdGrad A c m x₀ k = 0 := by
  rw [csdGrad_def, cyclicSteepestDescent_eq_of_csdGrad_eq_zero h0 hk, ← csdGrad_def, h0]

/-- Stationary cycle-stepsize absorption: once `csdGrad A c m x₀ k₀ = 0`, every subsequent cycle
boundary `m * ℓ ≥ k₀` has `quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) = 0`. -/
theorem quadExactStepsize_csdGrad_eq_zero_of_le {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι}
    {m : ℕ} {x₀ : EuclideanSpace ℝ ι} {k₀ ℓ : ℕ}
    (h0 : csdGrad A c m x₀ k₀ = 0) (hle : k₀ ≤ m * ℓ) :
    quadExactStepsize A (csdGrad A c m x₀ (m * ℓ)) = 0 := by
  rw [csdGrad_eq_zero_of_le h0 hle, quadExactStepsize_zero]

/-- Under `A.PosDef`, once `csdGrad A c m x₀ k₀ = 0`, every CSD iterate `k ≥ k₀` equals
`quadMinimizer A c`. -/
theorem cyclicSteepestDescent_eq_quadMinimizer_of_csdGrad_eq_zero [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : EuclideanSpace ℝ ι} {m : ℕ}
    {x₀ : EuclideanSpace ℝ ι} {k₀ k : ℕ}
    (h0 : csdGrad A c m x₀ k₀ = 0) (hk : k₀ ≤ k) :
    cyclicSteepestDescent A c m x₀ k = quadMinimizer A c :=
  (quadGrad_eq_zero_iff_of_posDef hA).mp (csdGrad_eq_zero_of_le h0 hk)

/-- Under `A.PosDef`, once `csdGrad A c m x₀ k₀ = 0`, `csdError A c m x₀ k = 0` for all
`k ≥ k₀`. -/
theorem csdError_eq_zero_of_csdGrad_eq_zero [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c : EuclideanSpace ℝ ι} {m : ℕ} {x₀ : EuclideanSpace ℝ ι} {k₀ k : ℕ}
    (h0 : csdGrad A c m x₀ k₀ = 0) (hk : k₀ ≤ k) :
    csdError A c m x₀ k = 0 := by
  rw [csdError_eq_euclideanLin_inv_csdGrad hA, csdGrad_eq_zero_of_le h0 hk, map_zero]

/-- If the gradient at cycle boundary `m * ℓ` lies in an eigenspace of `euclideanLin A` with
nonzero eigenvalue `lam`, CSD terminates in one update at `m * ℓ + 1`. -/
theorem csdGrad_cycle_succ_eq_zero_of_eigenvector {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι}
    {m : ℕ} {x₀ : EuclideanSpace ℝ ι} {ℓ : ℕ} {lam : ℝ} (hlam : lam ≠ 0)
    (heig : euclideanLin A (csdGrad A c m x₀ (m * ℓ)) = lam • csdGrad A c m x₀ (m * ℓ)) :
    csdGrad A c m x₀ (m * ℓ + 1) = 0 := by
  rw [csdGrad_succ, csdStepsize_mul_left]
  set g := csdGrad A c m x₀ (m * ℓ)
  by_cases hg : g = 0
  · simp [hg]
  · rw [quadExactStepsize_of_eigenvector hg hlam heig, heig, smul_smul, one_div_mul_cancel hlam,
      one_smul, sub_self]

/-- Single-eigenspace one-step termination at `k = 1`: if `quadGrad A c x₀` is an eigenvector of
`euclideanLin A` with nonzero eigenvalue `lam`, then `csdGrad A c m x₀ 1 = 0`. -/
theorem csdGrad_one_eq_zero_of_eigenvector {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι}
    (m : ℕ) {x₀ : EuclideanSpace ℝ ι} {lam : ℝ} (hlam : lam ≠ 0)
    (heig : euclideanLin A (quadGrad A c x₀) = lam • quadGrad A c x₀) :
    csdGrad A c m x₀ 1 = 0 := by
  have h := csdGrad_cycle_succ_eq_zero_of_eigenvector (m := m) (x₀ := x₀) (ℓ := 0) hlam
    (by simpa using heig)
  simpa using h

/-- Single-eigenspace termination for all `k ≥ 1`: if `quadGrad A c x₀` lies in an eigenspace of
`euclideanLin A` with nonzero eigenvalue `lam`, then `csdGrad A c m x₀ k = 0` for all `k ≥ 1`. -/
theorem csdGrad_eq_zero_of_eigenvector {A : Matrix ι ι ℝ} {c : EuclideanSpace ℝ ι}
    (m : ℕ) {x₀ : EuclideanSpace ℝ ι} {lam : ℝ} (hlam : lam ≠ 0)
    (heig : euclideanLin A (quadGrad A c x₀) = lam • quadGrad A c x₀)
    {k : ℕ} (hk : 1 ≤ k) :
    csdGrad A c m x₀ k = 0 :=
  csdGrad_eq_zero_of_le (csdGrad_one_eq_zero_of_eigenvector m hlam heig) hk

/-- Under `A.PosDef`, if `quadGrad A c x₀` lies in an eigenspace of `euclideanLin A` with nonzero
eigenvalue `lam`, then `cyclicSteepestDescent A c m x₀ k = quadMinimizer A c` for all `k ≥ 1`. -/
theorem cyclicSteepestDescent_eq_quadMinimizer_of_eigenvector [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {c : EuclideanSpace ℝ ι} (m : ℕ)
    {x₀ : EuclideanSpace ℝ ι} {lam : ℝ} (hlam : lam ≠ 0)
    (heig : euclideanLin A (quadGrad A c x₀) = lam • quadGrad A c x₀)
    {k : ℕ} (hk : 1 ≤ k) :
    cyclicSteepestDescent A c m x₀ k = quadMinimizer A c :=
  cyclicSteepestDescent_eq_quadMinimizer_of_csdGrad_eq_zero hA
    (csdGrad_one_eq_zero_of_eigenvector m hlam heig) hk

/-- Under `A.PosDef`, if `quadGrad A c x₀` lies in an eigenspace of `euclideanLin A` with nonzero
eigenvalue `lam`, then `csdError A c m x₀ k = 0` for all `k ≥ 1`. -/
theorem csdError_eq_zero_of_eigenvector [DecidableEq ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {c : EuclideanSpace ℝ ι} (m : ℕ) {x₀ : EuclideanSpace ℝ ι} {lam : ℝ} (hlam : lam ≠ 0)
    (heig : euclideanLin A (quadGrad A c x₀) = lam • quadGrad A c x₀)
    {k : ℕ} (hk : 1 ≤ k) :
    csdError A c m x₀ k = 0 :=
  csdError_eq_zero_of_csdGrad_eq_zero hA (csdGrad_one_eq_zero_of_eigenvector m hlam heig) hk

/-- On a one-dimensional index type `[Unique ι]`, every matrix `A` acts on `EuclideanSpace ℝ ι` as
scalar multiplication by `A default default`. -/
theorem euclideanLin_apply_of_unique [Unique ι] (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanLin A x = A default default • x := by
  ext i
  rw [Unique.eq_default i]
  change (euclideanLin A x).ofLp default = A default default * x.ofLp default
  simp [euclideanLin_ofLp, Matrix.mulVec, dotProduct]

/-- On a one-dimensional index type `[Unique ι]` (such as `Fin 1`), CSD terminates after one
update (`k ≥ 1`) for every positive-definite matrix `A`, right-hand side `c`, cycle length `m`,
and initial point `x₀`. -/
theorem csdGrad_eq_zero_of_unique [Unique ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    csdGrad A c m x₀ k = 0 :=
  csdGrad_eq_zero_of_eigenvector m (hA.diag_pos (i := default)).ne'
    (euclideanLin_apply_of_unique A (quadGrad A c x₀)) hk

/-- On a one-dimensional index type `[Unique ι]`, `cyclicSteepestDescent A c m x₀ k =
quadMinimizer A c` for all `k ≥ 1` whenever `A.PosDef`. -/
theorem cyclicSteepestDescent_eq_quadMinimizer_of_unique [DecidableEq ι] [Unique ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (c : EuclideanSpace ℝ ι) (m : ℕ)
    (x₀ : EuclideanSpace ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    cyclicSteepestDescent A c m x₀ k = quadMinimizer A c :=
  (quadGrad_eq_zero_iff_of_posDef hA).mp (csdGrad_eq_zero_of_unique hA c m x₀ hk)

/-- On a one-dimensional index type `[Unique ι]`, `csdError A c m x₀ k = 0` for all `k ≥ 1`
whenever `A.PosDef`. -/
theorem csdError_eq_zero_of_unique [DecidableEq ι] [Unique ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    csdError A c m x₀ k = 0 := by
  rw [csdError_eq_euclideanLin_inv_csdGrad hA, csdGrad_eq_zero_of_unique hA c m x₀ hk, map_zero]

/-- On any `[Subsingleton ι]` index type (`card ι ≤ 1`), `csdGrad A c m x₀ k = 0` for all `k ≥ 1`
whenever `A.PosDef`. -/
theorem csdGrad_eq_zero_of_subsingleton [Subsingleton ι] {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (c : EuclideanSpace ℝ ι) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) {k : ℕ} (hk : 1 ≤ k) :
    csdGrad A c m x₀ k = 0 := by
  rcases isEmpty_or_nonempty ι with h | hne
  · ext i; exact h.elim i
  · obtain ⟨i₀⟩ := hne
    let _ : Unique ι := uniqueOfSubsingleton i₀
    exact csdGrad_eq_zero_of_unique hA c m x₀ hk

end CyclicSteepestDescent

end Optimization

