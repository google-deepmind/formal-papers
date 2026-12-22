module

public import PaperLib.Analysis.Convex.LegendreHessian
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Hessian

/-!
# Self-Concordant and Strongly Self-Concordant Functions: Local Norms and Newton Steps

Foundational definitions and second-order calculus API for self-concordant and strongly
self-concordant minimization on `EuclideanSpace ℝ ι`:

1. **Standard-basis Hessian matrix, local/dual norms, Newton decrement, and Newton steps**:
   `Optimization.hessianMat` (built on `TauCeti.hessianMatrix` in `EuclideanSpace.basisFun ι ℝ`),
   `Optimization.hessianLocalNorm`, `Optimization.hessianDualNorm`, `Optimization.newtonDecrement`,
   `Optimization.dampedNewtonDir`, `Optimization.dampedNewtonStep`, `Optimization.pureNewtonStep`,
   and segment-averaged Hessian `Optimization.averageHessianMat`.
2. **Self-concordance and strong self-concordance predicates**:
   `Optimization.IsSelfConcordant` (Nesterov–Nemirovski third-derivative bound) and
   `Optimization.IsStronglySelfConcordant` (Rodomanov–Nesterov four-point Loewner bound), together
   with quadratic-form/operator bridges, symmetry, continuity, positive semidefiniteness under
   convexity, and the local-norm reformulation `Optimization.isSelfConcordant_iff_hessianLocalNorm`.
3. **Positive-definite Newton step identities and gradient Taylor integral formulas**:
   definiteness of local/dual norms and Newton decrement, step-length and directional-derivative
   identities, segment-averaged Hessian entry/quadratic-form integral formulas, and exact gradient
   linearization along arbitrary displacements and damped Newton steps.
4. **Equivalence between strict convexity and positive-definite Hessians**:
   `Optimization.strictConvexOn_univ_of_posDef_hessianMat` and the converse
   `Optimization.IsStronglySelfConcordant.posDef_hessianMat` under strong self-concordance, plus
   two-dimensional quadratic and constant benchmark witnesses demonstrating non-vacuity and
   hypothesis sharpness.

## Main declarations

* `Optimization.hessianMat`, `Optimization.hessianLocalNorm`, `Optimization.hessianDualNorm`,
  `Optimization.newtonDecrement`, `Optimization.dampedNewtonDir`, `Optimization.dampedNewtonStep`,
  `Optimization.pureNewtonStep`, `Optimization.averageHessianMat`.
* `Optimization.IsSelfConcordant`, `Optimization.IsStronglySelfConcordant`,
  `Optimization.isSelfConcordant_iff_hessianLocalNorm`.
* `Optimization.hessianMat_mulVec`, `Optimization.dotProduct_hessianMat_mulVec`,
  `Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator`,
  `Optimization.isSymm_hessianMat`, `Optimization.isHermitian_hessianMat`,
  `Optimization.continuous_hessianMat`, `Optimization.posSemidef_hessianMat`.
* `Optimization.hessianLocalNorm_eq_zero_iff`, `Optimization.hessianDualNorm_eq_zero_iff`,
  `Optimization.newtonDecrement_eq_zero_iff`, `Optimization.hessianLocalNorm_dampedNewtonDir`,
  `Optimization.hessianLocalNorm_dampedNewtonStep_sub`,
  `Optimization.hessianLocalNorm_pureNewtonStep_sub`,
  `Optimization.inner_gradient_dampedNewtonDir`.
* `Optimization.averageHessianMat_apply`, `Optimization.dotProduct_averageHessianMat_mulVec`,
  `Optimization.gradient_ofLp_eq_add_averageHessianMat_mulVec`,
  `Optimization.gradient_dampedNewtonStep_ofLp`.
* `Optimization.strictConvexOn_univ_of_posDef_hessianMat`,
  `Optimization.IsStronglySelfConcordant.posDef_hessianMat`.
* `Optimization.halfNormSq2D`, `Optimization.hessianMat_halfNormSq2D`,
  `Optimization.hessianLocalNorm_halfNormSq2D`, `Optimization.newtonDecrement_halfNormSq2D`,
  `Optimization.pureNewtonStep_halfNormSq2D`, `Optimization.isSelfConcordant_halfNormSq2D`,
  `Optimization.isStronglySelfConcordant_halfNormSq2D`,
  `Optimization.isStronglySelfConcordant_const_zero_fin_two`,
  `Optimization.not_posDef_hessianMat_const_zero_fin_two`.

## References

* Nick Tsipinakis, Panos Parpas, *Convergence rates of Newton's method for strongly
  self-concordant minimization*, arXiv:2507.23558 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter InnerProductSpace MeasureTheory Set
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace Optimization

section CoreDefs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standard-basis Hessian matrix of `f : EuclideanSpace ℝ ι → ℝ` at `x`, defined as
`TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) f x`. -/
noncomputable def hessianMat (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) f x

theorem hessianMat_def (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    hessianMat f x = TauCeti.hessianMatrix (EuclideanSpace.basisFun ι ℝ) f x := rfl

@[simp, grind =] theorem hessianMat_apply (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι)
    (i j : ι) : hessianMat f x i j =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  rw [hessianMat_def, TauCeti.hessianMatrix_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_apply]

@[simp] theorem det_hessianMat (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    (hessianMat f x).det = (TauCeti.hessianOperator f x).det :=
  TauCeti.det_hessianMatrix (EuclideanSpace.basisFun ι ℝ) f x

@[simp] theorem hessianMat_const (c : ℝ) (x : EuclideanSpace ℝ ι) :
    hessianMat (fun _ ↦ c) x = 0 := by
  ext i j; rw [hessianMat_apply, show fderiv ℝ (fun _ : EuclideanSpace ℝ ι ↦ c) = fun _ ↦ 0
    from funext fun _ ↦ fderiv_const_apply c, fderiv_const_apply]; simp

/-- Local seminorm `‖y‖_x = √(yᵀ ∇²f(x) y)` induced by `hessianMat f x`. -/
noncomputable def hessianLocalNorm (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (y.ofLp ⬝ᵥ (hessianMat f x *ᵥ y.ofLp))

theorem hessianLocalNorm_def (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    hessianLocalNorm f x y = Real.sqrt (y.ofLp ⬝ᵥ (hessianMat f x *ᵥ y.ofLp)) := rfl

@[simp, grind =] theorem hessianLocalNorm_zero (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : hessianLocalNorm f x 0 = 0 := by simp [hessianLocalNorm_def]

@[simp, grind =] theorem hessianLocalNorm_neg (f : EuclideanSpace ℝ ι → ℝ)
    (x y : EuclideanSpace ℝ ι) : hessianLocalNorm f x (-y) = hessianLocalNorm f x y := by
  simp [hessianLocalNorm_def, Matrix.mulVec_neg]

/-- Symmetry of `hessianLocalNorm` in displacements `y - z` and `z - y`. -/
theorem hessianLocalNorm_sub_comm (f : EuclideanSpace ℝ ι → ℝ) (x y z : EuclideanSpace ℝ ι) :
    hessianLocalNorm f x (y - z) = hessianLocalNorm f x (z - y) := by
  rw [← neg_sub z y, hessianLocalNorm_neg]

@[simp, grind =] theorem hessianLocalNorm_smul (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (c : ℝ) (y : EuclideanSpace ℝ ι) :
    hessianLocalNorm f x (c • y) = |c| * hessianLocalNorm f x y := by
  rw [hessianLocalNorm_def, hessianLocalNorm_def, WithLp.ofLp_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `hessianLocalNorm` is always nonnegative. -/
theorem hessianLocalNorm_nonneg (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    0 ≤ hessianLocalNorm f x y := Real.sqrt_nonneg _

/-- Dual local seminorm `‖y‖_x^* = √(yᵀ ∇²f(x)⁻¹ y)` induced by `(hessianMat f x)⁻¹`. -/
noncomputable def hessianDualNorm (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  Real.sqrt (y.ofLp ⬝ᵥ ((hessianMat f x)⁻¹ *ᵥ y.ofLp))

theorem hessianDualNorm_def (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    hessianDualNorm f x y = Real.sqrt (y.ofLp ⬝ᵥ ((hessianMat f x)⁻¹ *ᵥ y.ofLp)) := rfl

@[simp, grind =] theorem hessianDualNorm_zero (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : hessianDualNorm f x 0 = 0 := by simp [hessianDualNorm_def]

@[simp, grind =] theorem hessianDualNorm_neg (f : EuclideanSpace ℝ ι → ℝ)
    (x y : EuclideanSpace ℝ ι) : hessianDualNorm f x (-y) = hessianDualNorm f x y := by
  simp [hessianDualNorm_def, Matrix.mulVec_neg]

/-- Symmetry of `hessianDualNorm` in displacements `y - z` and `z - y`. -/
theorem hessianDualNorm_sub_comm (f : EuclideanSpace ℝ ι → ℝ) (x y z : EuclideanSpace ℝ ι) :
    hessianDualNorm f x (y - z) = hessianDualNorm f x (z - y) := by
  rw [← neg_sub z y, hessianDualNorm_neg]

@[simp, grind =] theorem hessianDualNorm_smul (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) (c : ℝ) (y : EuclideanSpace ℝ ι) :
    hessianDualNorm f x (c • y) = |c| * hessianDualNorm f x y := by
  rw [hessianDualNorm_def, hessianDualNorm_def, WithLp.ofLp_smul, Matrix.mulVec_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

/-- `hessianDualNorm` is always nonnegative. -/
theorem hessianDualNorm_nonneg (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    0 ≤ hessianDualNorm f x y := Real.sqrt_nonneg _

/-- Newton decrement `λ(x) = ‖∇f(x)‖_x^* = √(∇f(x)ᵀ ∇²f(x)⁻¹ ∇f(x))`. -/
noncomputable def newtonDecrement (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  hessianDualNorm f x (gradient f x)

theorem newtonDecrement_def (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    newtonDecrement f x = hessianDualNorm f x (gradient f x) := rfl

/-- `newtonDecrement` is always nonnegative. -/
theorem newtonDecrement_nonneg (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    0 ≤ newtonDecrement f x := hessianDualNorm_nonneg f x (gradient f x)

/-- Damped Newton search direction `d = -(1 / (1 + α)) ∇²f(x)⁻¹ ∇f(x)`. -/
noncomputable def dampedNewtonDir (f : EuclideanSpace ℝ ι → ℝ) (α : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  -(1 / (1 + α)) • WithLp.toLp 2 ((hessianMat f x)⁻¹ *ᵥ (gradient f x).ofLp)

theorem dampedNewtonDir_def (f : EuclideanSpace ℝ ι → ℝ) (α : ℝ) (x : EuclideanSpace ℝ ι) :
    dampedNewtonDir f α x =
      -(1 / (1 + α)) • WithLp.toLp 2 ((hessianMat f x)⁻¹ *ᵥ (gradient f x).ofLp) := rfl

@[simp, grind =] theorem dampedNewtonDir_ofLp (f : EuclideanSpace ℝ ι → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ ι) : (dampedNewtonDir f α x).ofLp =
      -(1 / (1 + α)) • ((hessianMat f x)⁻¹ *ᵥ (gradient f x).ofLp) := by
  simp [dampedNewtonDir_def]

@[simp, grind =] theorem dampedNewtonDir_zero (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    dampedNewtonDir f 0 x = -WithLp.toLp 2 ((hessianMat f x)⁻¹ *ᵥ (gradient f x).ofLp) := by
  simp [dampedNewtonDir_def]

/-- Damped Newton iterate `x + dampedNewtonDir f α x = x - (1 / (1 + α)) ∇²f(x)⁻¹ ∇f(x)`. -/
noncomputable def dampedNewtonStep (f : EuclideanSpace ℝ ι → ℝ) (α : ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  x + dampedNewtonDir f α x

theorem dampedNewtonStep_def (f : EuclideanSpace ℝ ι → ℝ) (α : ℝ) (x : EuclideanSpace ℝ ι) :
    dampedNewtonStep f α x = x + dampedNewtonDir f α x := rfl

/-- Pure (undamped) Newton iterate `x - ∇²f(x)⁻¹ ∇f(x)`. -/
noncomputable def pureNewtonStep (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  x - WithLp.toLp 2 ((hessianMat f x)⁻¹ *ᵥ (gradient f x).ofLp)

theorem pureNewtonStep_def (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    pureNewtonStep f x = x - WithLp.toLp 2 ((hessianMat f x)⁻¹ *ᵥ (gradient f x).ofLp) := rfl

/-- Subtraction form `x - (1 / (1 + α)) ∇²f(x)⁻¹ ∇f(x)` of `dampedNewtonStep`. -/
theorem dampedNewtonStep_eq_sub (f : EuclideanSpace ℝ ι → ℝ) (α : ℝ) (x : EuclideanSpace ℝ ι) :
    dampedNewtonStep f α x =
      x - (1 / (1 + α)) • WithLp.toLp 2 ((hessianMat f x)⁻¹ *ᵥ (gradient f x).ofLp) := by
  rw [dampedNewtonStep_def, dampedNewtonDir_def, neg_smul, sub_eq_add_neg]

@[simp, grind =] theorem dampedNewtonStep_zero (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : dampedNewtonStep f 0 x = pureNewtonStep f x := by
  rw [dampedNewtonStep_eq_sub, pureNewtonStep_def]; simp

@[simp, grind =] theorem dampedNewtonStep_sub_self (f : EuclideanSpace ℝ ι → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ ι) : dampedNewtonStep f α x - x = dampedNewtonDir f α x :=
  add_sub_cancel_left x (dampedNewtonDir f α x)

@[simp, grind =] theorem pureNewtonStep_sub_self (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) :
    pureNewtonStep f x - x = -WithLp.toLp 2 ((hessianMat f x)⁻¹ *ᵥ (gradient f x).ofLp) := by
  rw [pureNewtonStep_def, sub_sub_cancel_left]

/-- Segment-averaged Hessian matrix `∫₀¹ ∇²f(x + t • (y - x)) dt`. -/
noncomputable def averageHessianMat (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    Matrix ι ι ℝ :=
  ∫ t in (0 : ℝ)..1, hessianMat f (x + t • (y - x))

theorem averageHessianMat_def (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    averageHessianMat f x y = ∫ t in (0 : ℝ)..1, hessianMat f (x + t • (y - x)) := rfl

@[simp, grind =] theorem averageHessianMat_self (f : EuclideanSpace ℝ ι → ℝ)
    (x : EuclideanSpace ℝ ι) : averageHessianMat f x x = hessianMat f x := by
  simp [averageHessianMat_def]

/-- Symmetry of the segment-averaged Hessian in its endpoints: `G(y, x) = G(x, y)`. -/
theorem averageHessianMat_comm (f : EuclideanSpace ℝ ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    averageHessianMat f y x = averageHessianMat f x y := by
  rw [averageHessianMat_def, averageHessianMat_def]
  have hseg : ∀ t : ℝ, y + t • (x - y) = x + (1 - t) • (y - x) := fun t ↦ by module
  simp_rw [hseg]
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1)
    (fun s : ℝ ↦ hessianMat f (x + s • (y - x))) (1 : ℝ)
  norm_num at h; exact h

/-- A function `f : EuclideanSpace ℝ ι → ℝ` is self-concordant with parameter `Msc ≥ 0` if `f` is
`C³`, globally convex, and satisfies `|D³f(x)[u, u, u]| ≤ 2 Msc (uᵀ ∇²f(x) u)^(3/2)` for all
`x, u`. -/
def IsSelfConcordant (f : EuclideanSpace ℝ ι → ℝ) (Msc : ℝ) : Prop :=
  0 ≤ Msc ∧ ContDiff ℝ 3 f ∧ ConvexOn ℝ Set.univ f ∧
    ∀ x u : EuclideanSpace ℝ ι,
      |iteratedFDeriv ℝ 3 f x ![u, u, u]| ≤
        2 * Msc * (u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2)

theorem isSelfConcordant_def (f : EuclideanSpace ℝ ι → ℝ) (Msc : ℝ) :
    IsSelfConcordant f Msc =
      (0 ≤ Msc ∧ ContDiff ℝ 3 f ∧ ConvexOn ℝ Set.univ f ∧
        ∀ x u : EuclideanSpace ℝ ι,
          |iteratedFDeriv ℝ 3 f x ![u, u, u]| ≤
            2 * Msc * (u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2)) := rfl

@[grind =] theorem isSelfConcordant_iff {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} :
    IsSelfConcordant f Msc ↔
      0 ≤ Msc ∧ ContDiff ℝ 3 f ∧ ConvexOn ℝ Set.univ f ∧
        ∀ x u : EuclideanSpace ℝ ι,
          |iteratedFDeriv ℝ 3 f x ![u, u, u]| ≤
            2 * Msc * (u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2) := Iff.rfl

/-- Parameter nonnegativity extracted from `IsSelfConcordant`. -/
theorem IsSelfConcordant.nonneg {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) : 0 ≤ Msc := hf.1

/-- `C³` regularity extracted from `IsSelfConcordant`. -/
theorem IsSelfConcordant.contDiff {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) : ContDiff ℝ 3 f := hf.2.1

/-- Global convexity extracted from `IsSelfConcordant`. -/
theorem IsSelfConcordant.convexOn {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) : ConvexOn ℝ Set.univ f := hf.2.2.1

/-- Third-derivative bound extracted from `IsSelfConcordant`. -/
theorem IsSelfConcordant.bound {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ}
    (hf : IsSelfConcordant f Msc) (x u : EuclideanSpace ℝ ι) :
    |iteratedFDeriv ℝ 3 f x ![u, u, u]| ≤
      2 * Msc * (u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2) := hf.2.2.2 x u

/-- A function `f : EuclideanSpace ℝ ι → ℝ` is strongly self-concordant with parameter `M > 0` if
`f` is `C²`, globally convex, and satisfies the Loewner bound
`∇²f(y) - ∇²f(x) ≤ (M ‖x - y‖_z) ∇²f(w)` for all `x, y, z, w`. -/
def IsStronglySelfConcordant (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ) : Prop :=
  0 < M ∧ ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
    ∀ x y z w : EuclideanSpace ℝ ι,
      hessianMat f y - hessianMat f x ≤ (M * hessianLocalNorm f z (x - y)) • hessianMat f w

theorem isStronglySelfConcordant_def (f : EuclideanSpace ℝ ι → ℝ) (M : ℝ) :
    IsStronglySelfConcordant f M =
      (0 < M ∧ ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
        ∀ x y z w : EuclideanSpace ℝ ι,
          hessianMat f y - hessianMat f x ≤
            (M * hessianLocalNorm f z (x - y)) • hessianMat f w) := rfl

@[grind =] theorem isStronglySelfConcordant_iff {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ} :
    IsStronglySelfConcordant f M ↔
      0 < M ∧ ContDiff ℝ 2 f ∧ ConvexOn ℝ Set.univ f ∧
        ∀ x y z w : EuclideanSpace ℝ ι,
          hessianMat f y - hessianMat f x ≤
            (M * hessianLocalNorm f z (x - y)) • hessianMat f w := Iff.rfl

/-- Parameter positivity extracted from `IsStronglySelfConcordant`. -/
theorem IsStronglySelfConcordant.pos {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) : 0 < M := hf.1

/-- `C²` regularity extracted from `IsStronglySelfConcordant`. -/
theorem IsStronglySelfConcordant.contDiff {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) : ContDiff ℝ 2 f := hf.2.1

/-- Global convexity extracted from `IsStronglySelfConcordant`. -/
theorem IsStronglySelfConcordant.convexOn {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) : ConvexOn ℝ Set.univ f := hf.2.2.1

/-- Four-point Hessian Loewner bound extracted from `IsStronglySelfConcordant`. -/
theorem IsStronglySelfConcordant.hessianMat_sub_le {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (x y z w : EuclideanSpace ℝ ι) :
    hessianMat f y - hessianMat f x ≤ (M * hessianLocalNorm f z (x - y)) • hessianMat f w :=
  hf.2.2.2 x y z w

/-! ### Quadratic-form and regularity bridges -/

/-- Matrix–vector action of `hessianMat f x` coincides in coordinates with
`TauCeti.hessianOperator f x`. -/
theorem hessianMat_mulVec (f : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    hessianMat f x *ᵥ v.ofLp = (TauCeti.hessianOperator f x v).ofLp := by
  ext i; rw [Matrix.mulVec, dotProduct]
  simp only [hessianMat_apply, ← TauCeti.inner_hessianOperator_left]
  have hv : v = ∑ j : ι, v.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [EuclideanSpace.inner_single_right, mul_comm]

/-- Bilinear pairing of `hessianMat f x` equals the inner product with
`TauCeti.hessianOperator f x`. -/
theorem dotProduct_hessianMat_mulVec_eq_inner_hessianOperator (f : EuclideanSpace ℝ ι → ℝ)
    (x u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ (hessianMat f x *ᵥ v.ofLp) = ⟪TauCeti.hessianOperator f x v, u⟫_ℝ := by
  rw [hessianMat_mulVec, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]

/-- Bilinear pairing `uᵀ ∇²f(x) v` equals the second Fréchet derivative
`fderiv ℝ (fderiv ℝ f) x v u`. -/
theorem dotProduct_hessianMat_mulVec (f : EuclideanSpace ℝ ι → ℝ) (x u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ (hessianMat f x *ᵥ v.ofLp) = fderiv ℝ (fderiv ℝ f) x v u := by
  rw [dotProduct_hessianMat_mulVec_eq_inner_hessianOperator, TauCeti.inner_hessianOperator_left]

/-- At a `C²` point `x`, `hessianMat f x` is symmetric. -/
theorem isSymm_hessianMat {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) : (hessianMat f x).IsSymm := by
  rw [Matrix.IsSymm, hessianMat_def, TauCeti.hessianMatrix_transpose _ hf]

/-- At a `C²` point `x`, `hessianMat f x` is Hermitian. -/
theorem isHermitian_hessianMat {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) : (hessianMat f x).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hessianMat hf)

/-- For a globally `C²` function `f`, the Hessian matrix map `x ↦ hessianMat f x` is continuous. -/
theorem continuous_hessianMat {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (hessianMat f) := by
  have hd2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) le_rfl).continuous
  refine continuous_pi fun i ↦ continuous_pi fun j ↦ ?_
  simp_rw [hessianMat_apply]
  exact (hd2.clm_apply continuous_const).clm_apply continuous_const

/-- For a globally `C²` convex function `f`, `hessianMat f x` is positive semidefinite at every
point `x`. -/
theorem posSemidef_hessianMat {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ Set.univ f) (x : EuclideanSpace ℝ ι) : (hessianMat f x).PosSemidef := by
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient (x := x) univ_mem
    (Eventually.of_forall (hf.differentiable (by norm_num)))
    (hf.contDiffAt (x := x)).hasFDerivAt_gradient
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_hessianMat (hf.contDiffAt (x := x))) fun w ↦ ?_
  rw [star_trivial, ← WithLp.ofLp_toLp 2 w, dotProduct_hessianMat_mulVec_eq_inner_hessianOperator]
  simpa only [ContinuousLinearMap.coe_coe, RCLike.re_to_real] using hpos.2 (WithLp.toLp 2 w)

/-- Under `PosSemidef (hessianMat f x)`, squaring `hessianLocalNorm f x y` recovers
`yᵀ ∇²f(x) y`. -/
theorem sq_hessianLocalNorm_of_posSemidef {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (hessianMat f x).PosSemidef) (y : EuclideanSpace ℝ ι) :
    hessianLocalNorm f x y ^ 2 = y.ofLp ⬝ᵥ (hessianMat f x *ᵥ y.ofLp) := by
  rw [hessianLocalNorm_def, Real.sq_sqrt]
  simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg y.ofLp

/-- Under `PosSemidef (hessianMat f x)`, squaring `hessianDualNorm f x y` recovers
`yᵀ ∇²f(x)⁻¹ y`. -/
theorem sq_hessianDualNorm_of_posSemidef {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (hessianMat f x).PosSemidef) (y : EuclideanSpace ℝ ι) :
    hessianDualNorm f x y ^ 2 = y.ofLp ⬝ᵥ ((hessianMat f x)⁻¹ *ᵥ y.ofLp) := by
  rw [hessianDualNorm_def, Real.sq_sqrt]
  simpa only [star_trivial] using hH.inv.dotProduct_mulVec_nonneg y.ofLp

/-- Under `PosSemidef (hessianMat f x)`, squaring `newtonDecrement f x` recovers
`∇f(x)ᵀ ∇²f(x)⁻¹ ∇f(x)`. -/
theorem sq_newtonDecrement_of_posSemidef {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (hessianMat f x).PosSemidef) :
    newtonDecrement f x ^ 2 = (gradient f x).ofLp ⬝ᵥ ((hessianMat f x)⁻¹ *ᵥ (gradient f x).ofLp) :=
  sq_hessianDualNorm_of_posSemidef hH (gradient f x)

/-- Under `PosSemidef (hessianMat f x)`, `(uᵀ ∇²f(x) u)^(3/2) = ‖u‖_x^3`. -/
theorem rpow_three_div_two_dotProduct_hessianMat {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hH : (hessianMat f x).PosSemidef) (u : EuclideanSpace ℝ ι) :
    (u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp)) ^ ((3 : ℝ) / 2) = hessianLocalNorm f x u ^ 3 := by
  have hq : 0 ≤ u.ofLp ⬝ᵥ (hessianMat f x *ᵥ u.ofLp) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_nonneg u.ofLp
  rw [hessianLocalNorm_def, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num

/-- Equivalent characterization of `IsSelfConcordant` writing the right-hand side directly in terms
of `hessianLocalNorm f x u ^ 3`. -/
theorem isSelfConcordant_iff_hessianLocalNorm {f : EuclideanSpace ℝ ι → ℝ} {Msc : ℝ} :
    IsSelfConcordant f Msc ↔
      0 ≤ Msc ∧ ContDiff ℝ 3 f ∧ ConvexOn ℝ Set.univ f ∧
        ∀ x u : EuclideanSpace ℝ ι,
          |iteratedFDeriv ℝ 3 f x ![u, u, u]| ≤ 2 * Msc * hessianLocalNorm f x u ^ 3 := by
  rw [isSelfConcordant_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hf3 ↦ and_congr_right fun hconv ↦
    forall₂_congr fun x u ↦ ?_
  rw [rpow_three_div_two_dotProduct_hessianMat
    (posSemidef_hessianMat (hf3.of_le (by norm_num)) hconv x) u]

/-! ### Positive-definite Newton step identities -/

/-- When `hessianMat f x` is positive definite, `hessianLocalNorm f x y = 0` iff `y = 0`. -/
theorem hessianLocalNorm_eq_zero_iff {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (hessianMat f x).PosDef) (y : EuclideanSpace ℝ ι) :
    hessianLocalNorm f x y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun hy ↦ by rw [hy, hessianLocalNorm_zero]⟩
  have hq : 0 ≤ y.ofLp ⬝ᵥ (hessianMat f x *ᵥ y.ofLp) := by
    simpa only [star_trivial] using hH.posSemidef.dotProduct_mulVec_nonneg y.ofLp
  have h0 : y.ofLp ⬝ᵥ (hessianMat f x *ᵥ y.ofLp) = 0 := (Real.sqrt_eq_zero hq).mp h
  by_contra hy
  have hy' : y.ofLp ≠ 0 := fun hlp ↦ hy ((WithLp.ofLp_eq_zero _).mp hlp)
  have hpos : 0 < y.ofLp ⬝ᵥ (hessianMat f x *ᵥ y.ofLp) := by
    simpa only [star_trivial] using hH.dotProduct_mulVec_pos hy'
  exact hpos.ne' h0

/-- When `hessianMat f x` is positive definite, `0 < hessianLocalNorm f x y` iff `y ≠ 0`. -/
theorem hessianLocalNorm_pos_iff {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (hessianMat f x).PosDef) (y : EuclideanSpace ℝ ι) :
    0 < hessianLocalNorm f x y ↔ y ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (hessianLocalNorm_nonneg f x y), ne_comm,
    not_iff_not, hessianLocalNorm_eq_zero_iff hH]

/-- When `hessianMat f x` is positive definite, `hessianDualNorm f x y = 0` iff `y = 0`. -/
theorem hessianDualNorm_eq_zero_iff {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (hessianMat f x).PosDef) (y : EuclideanSpace ℝ ι) :
    hessianDualNorm f x y = 0 ↔ y = 0 := by
  refine ⟨fun h ↦ ?_, fun hy ↦ by rw [hy, hessianDualNorm_zero]⟩
  have hq : 0 ≤ y.ofLp ⬝ᵥ ((hessianMat f x)⁻¹ *ᵥ y.ofLp) := by
    simpa only [star_trivial] using hH.inv.posSemidef.dotProduct_mulVec_nonneg y.ofLp
  have h0 : y.ofLp ⬝ᵥ ((hessianMat f x)⁻¹ *ᵥ y.ofLp) = 0 := (Real.sqrt_eq_zero hq).mp h
  by_contra hy
  have hy' : y.ofLp ≠ 0 := fun hlp ↦ hy ((WithLp.ofLp_eq_zero _).mp hlp)
  have hpos : 0 < y.ofLp ⬝ᵥ ((hessianMat f x)⁻¹ *ᵥ y.ofLp) := by
    simpa only [star_trivial] using hH.inv.dotProduct_mulVec_pos hy'
  exact hpos.ne' h0

/-- When `hessianMat f x` is positive definite, `0 < hessianDualNorm f x y` iff `y ≠ 0`. -/
theorem hessianDualNorm_pos_iff {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (hessianMat f x).PosDef) (y : EuclideanSpace ℝ ι) :
    0 < hessianDualNorm f x y ↔ y ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (hessianDualNorm_nonneg f x y), ne_comm,
    not_iff_not, hessianDualNorm_eq_zero_iff hH]

/-- When `hessianMat f x` is positive definite, the Newton decrement vanishes iff `x` is a
stationary point (`gradient f x = 0`). -/
theorem newtonDecrement_eq_zero_iff {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (hessianMat f x).PosDef) : newtonDecrement f x = 0 ↔ gradient f x = 0 :=
  hessianDualNorm_eq_zero_iff hH (gradient f x)

/-- When `hessianMat f x` is positive definite, `0 < newtonDecrement f x` iff
`gradient f x ≠ 0`. -/
theorem newtonDecrement_pos_iff {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (hessianMat f x).PosDef) : 0 < newtonDecrement f x ↔ gradient f x ≠ 0 :=
  hessianDualNorm_pos_iff hH (gradient f x)

/-- When `hessianMat f x` is positive definite, `∇²f(x)⁻¹` maps the dual local norm isometrically
to the primal local norm. -/
theorem hessianLocalNorm_inv_mulVec {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hH : (hessianMat f x).PosDef) (y : EuclideanSpace ℝ ι) :
    hessianLocalNorm f x (WithLp.toLp 2 ((hessianMat f x)⁻¹ *ᵥ y.ofLp)) =
      hessianDualNorm f x y := by
  have hdet : IsUnit (hessianMat f x).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  rw [hessianLocalNorm_def, hessianDualNorm_def, WithLp.ofLp_toLp, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec, dotProduct_comm]

/-- Local norm of the damped Newton direction: for `-1 < α` and positive-definite Hessian at `x`,
`‖dampedNewtonDir f α x‖_x = λ(x) / (1 + α)`. -/
theorem hessianLocalNorm_dampedNewtonDir {f : EuclideanSpace ℝ ι → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : -1 < α) (hH : (hessianMat f x).PosDef) :
    hessianLocalNorm f x (dampedNewtonDir f α x) = newtonDecrement f x / (1 + α) := by
  have hpos : 0 < 1 + α := by linarith
  rw [dampedNewtonDir_def, hessianLocalNorm_smul, hessianLocalNorm_inv_mulVec hH,
    newtonDecrement_def, abs_neg, abs_of_pos (one_div_pos.mpr hpos), one_div_mul_eq_div]

/-- Local norm of the damped Newton displacement `x⁺ - x` for `0 ≤ α` and positive-definite Hessian
at `x`. -/
theorem hessianLocalNorm_dampedNewtonStep_sub {f : EuclideanSpace ℝ ι → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ ι} (hα : 0 ≤ α) (hH : (hessianMat f x).PosDef) :
    hessianLocalNorm f x (dampedNewtonStep f α x - x) = newtonDecrement f x / (1 + α) := by
  rw [dampedNewtonStep_sub_self, hessianLocalNorm_dampedNewtonDir (by linarith) hH]

/-- Local norm of the pure Newton displacement `pureNewtonStep f x - x` equals `λ(x)`. -/
theorem hessianLocalNorm_pureNewtonStep_sub {f : EuclideanSpace ℝ ι → ℝ}
    {x : EuclideanSpace ℝ ι} (hH : (hessianMat f x).PosDef) :
    hessianLocalNorm f x (pureNewtonStep f x - x) = newtonDecrement f x := by
  simpa using hessianLocalNorm_dampedNewtonStep_sub (le_refl (0 : ℝ)) hH

/-- Inner product of the gradient with the damped Newton direction:
`⟪∇f(x), d⟫_ℝ = -λ(x)² / (1 + α)`. -/
theorem inner_gradient_dampedNewtonDir {f : EuclideanSpace ℝ ι → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ ι} (hH : (hessianMat f x).PosDef) :
    ⟪gradient f x, dampedNewtonDir f α x⟫_ℝ = -(newtonDecrement f x ^ 2) / (1 + α) := by
  rw [dampedNewtonDir_def, real_inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct,
    WithLp.ofLp_toLp, star_trivial, dotProduct_comm,
    ← sq_newtonDecrement_of_posSemidef hH.posSemidef]
  ring

/-- Action of `hessianMat f x` on `dampedNewtonDir f α x` when `hessianMat f x` is positive
definite. -/
theorem hessianMat_mulVec_dampedNewtonDir {f : EuclideanSpace ℝ ι → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ ι} (hH : (hessianMat f x).PosDef) :
    hessianMat f x *ᵥ (dampedNewtonDir f α x).ofLp = -(1 / (1 + α)) • (gradient f x).ofLp := by
  have hdet : IsUnit (hessianMat f x).det := (Matrix.isUnit_iff_isUnit_det _).mp hH.isUnit
  rw [dampedNewtonDir_ofLp, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-! ### Gradient Taylor integral identities -/

private noncomputable def matrixEvalCLM (i j : ι) : Matrix ι ι ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 (fun A ↦ by rw [one_mul]; exact Matrix.norm_apply_le_norm A)

/-- Entrywise evaluation of `averageHessianMat f x y` for a `C²` function `f`. -/
theorem averageHessianMat_apply {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : EuclideanSpace ℝ ι) (i j : ι) :
    averageHessianMat f x y i j = ∫ t in (0 : ℝ)..1, hessianMat f (x + t • (y - x)) i j := by
  have hcont : Continuous fun t : ℝ ↦ hessianMat f (x + t • (y - x)) :=
    (continuous_hessianMat hf).comp (by fun_prop)
  rw [averageHessianMat_def]
  exact ((matrixEvalCLM i j).intervalIntegral_comp_comm
    (hcont.intervalIntegrable (μ := volume) 0 1)).symm

/-- For a `C²` function `f`, `averageHessianMat f x y` is symmetric. -/
theorem isSymm_averageHessianMat {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : EuclideanSpace ℝ ι) : (averageHessianMat f x y).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, averageHessianMat_apply hf, averageHessianMat_apply hf]
  exact intervalIntegral.integral_congr fun t _ ↦
    (isSymm_hessianMat (hf.contDiffAt (x := x + t • (y - x)))).apply i j

/-- For a `C²` function `f`, `averageHessianMat f x y` is Hermitian. -/
theorem isHermitian_averageHessianMat {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (x y : EuclideanSpace ℝ ι) : (averageHessianMat f x y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_averageHessianMat hf x y)

/-- Bilinear pairing of `averageHessianMat f x y` as a scalar segment integral of Hessian bilinear
forms. -/
theorem dotProduct_averageHessianMat_mulVec {f : EuclideanSpace ℝ ι → ℝ} (hf : ContDiff ℝ 2 f)
    (x y u v : EuclideanSpace ℝ ι) :
    u.ofLp ⬝ᵥ (averageHessianMat f x y *ᵥ v.ofLp) =
      ∫ t in (0 : ℝ)..1, u.ofLp ⬝ᵥ (hessianMat f (x + t • (y - x)) *ᵥ v.ofLp) := by
  let Q : Matrix ι ι ℝ →L[ℝ] ℝ := ∑ i : ι, u.ofLp i • ∑ j : ι, v.ofLp j • matrixEvalCLM i j
  have hQ : ∀ A : Matrix ι ι ℝ, Q A = u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) := fun A ↦ by
    simp only [Q, matrixEvalCLM, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (u.ofLp i * ·)
      (Finset.sum_congr rfl fun j _ ↦ mul_comm (v.ofLp j) (A i j))
  have hcont : Continuous fun t : ℝ ↦ hessianMat f (x + t • (y - x)) :=
    (continuous_hessianMat hf).comp (by fun_prop)
  simp_rw [← hQ]; rw [averageHessianMat_def]
  exact (Q.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 1)).symm

/-- Fundamental theorem of calculus for the gradient in coordinates:
`∇f(y) = ∇f(x) + (∫₀¹ ∇²f(x + t • (y - x)) dt) (y - x)`. -/
theorem gradient_ofLp_eq_add_averageHessianMat_mulVec {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (x y : EuclideanSpace ℝ ι) :
    (gradient f y).ofLp = (gradient f x).ofLp + averageHessianMat f x y *ᵥ (y - x).ofLp := by
  ext i
  let L : Matrix ι ι ℝ →L[ℝ] ℝ := ∑ j : ι, (y - x).ofLp j • matrixEvalCLM i j
  have hL : ∀ A : Matrix ι ι ℝ, L A = (A *ᵥ (y - x).ofLp) i := fun A ↦ by
    simp only [L, matrixEvalCLM, FunLike.coe_sum, Finset.sum_apply, Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm ((y - x).ofLp j) (A i j)
  have hcont : Continuous fun t : ℝ ↦ hessianMat f (x + t • (y - x)) :=
    (continuous_hessianMat hf).comp (by fun_prop)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (gradient f (x + s • (y - x))).ofLp i)
        ((hessianMat f (x + t • (y - x)) *ᵥ (y - x).ofLp) i) t := fun t _ ↦ by
    have hγ : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
      simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
    have hg := (hf.contDiffAt (x := x + t • (y - x))).hasDerivAt_gradient_comp hγ
    have hp := (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).hasFDerivAt.comp_hasDerivAt t hg
    have heq : ∀ w : EuclideanSpace ℝ ι, ⟪EuclideanSpace.single i (1 : ℝ), w⟫_ℝ = w.ofLp i :=
      fun w ↦ by simp [EuclideanSpace.inner_single_left]
    simpa only [Function.comp_def, innerSL_apply_apply, heq, hessianMat_mulVec] using hp
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ (hessianMat f (x + t • (y - x)) *ᵥ (y - x).ofLp) i) volume 0 1 := by
    simp_rw [← hL]; exact (L.continuous.comp hcont).intervalIntegrable (μ := volume) 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [show x + (1 : ℝ) • (y - x) = y by simp, show x + (0 : ℝ) • (y - x) = x by simp] at hftc
  have hmul : (averageHessianMat f x y *ᵥ (y - x).ofLp) i =
      ∫ t in (0 : ℝ)..1, (hessianMat f (x + t • (y - x)) *ᵥ (y - x).ofLp) i := by
    simp_rw [← hL]; rw [averageHessianMat_def]
    exact (L.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 1)).symm
  simp only [Pi.add_apply]; linarith

/-- Post-step gradient residual identity for the damped Newton step:
`∇f(x⁺) = (G_x(x⁺) - (1 + α) ∇²f(x)) d`. -/
theorem gradient_dampedNewtonStep_ofLp {f : EuclideanSpace ℝ ι → ℝ} {α : ℝ}
    {x : EuclideanSpace ℝ ι} (hf : ContDiff ℝ 2 f) (hH : (hessianMat f x).PosDef)
    (hα : 1 + α ≠ 0) :
    (gradient f (dampedNewtonStep f α x)).ofLp =
      (averageHessianMat f x (dampedNewtonStep f α x) - (1 + α) • hessianMat f x) *ᵥ
        (dampedNewtonDir f α x).ofLp := by
  rw [gradient_ofLp_eq_add_averageHessianMat_mulVec hf x (dampedNewtonStep f α x),
    dampedNewtonStep_sub_self, Matrix.sub_mulVec, Matrix.smul_mulVec,
    hessianMat_mulVec_dampedNewtonDir hH, smul_smul]
  have hc : (1 + α) * -(1 / (1 + α)) = -1 := by field_simp
  rw [hc, neg_one_smul, sub_neg_eq_add, add_comm]

/-! ### Equivalence between strict convexity and positive-definite Hessians -/

private lemma hasDerivAt_comp_line_first_and_second {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (x v : EuclideanSpace ℝ ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x + s • v)) ⟪v, gradient f (x + t • v)⟫_ℝ t ∧
      HasDerivAt (fun s : ℝ ↦ ⟪v, gradient f (x + s • v)⟫_ℝ)
        (v.ofLp ⬝ᵥ (hessianMat f (x + t • v) *ᵥ v.ofLp)) t := by
  have hγ : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add x
  have hd := (hf.differentiable (by norm_num) (x + t • v)).hasGradientAt.hasFDerivAt
  have hg := (hf.contDiffAt (x := x + t • v)).hasDerivAt_gradient_comp hγ
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, toDual_apply_apply, real_inner_comm] using
      hd.comp_hasDerivAt t hγ
  · simpa only [Function.comp_def, innerSL_apply_apply, real_inner_comm,
      dotProduct_hessianMat_mulVec_eq_inner_hessianOperator] using
      (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t hg

/-- A `C²` function on `EuclideanSpace ℝ ι` whose Hessian matrix is everywhere positive definite is
strictly convex on `Set.univ`. -/
theorem strictConvexOn_univ_of_posDef_hessianMat {f : EuclideanSpace ℝ ι → ℝ}
    (hf : ContDiff ℝ 2 f) (hpos : ∀ x : EuclideanSpace ℝ ι, (hessianMat f x).PosDef) :
    StrictConvexOn ℝ Set.univ f := by
  refine ⟨convex_univ, fun x _ y _ hne a b ha hb hab ↦ ?_⟩
  set v : EuclideanSpace ℝ ι := y - x
  have hv : v.ofLp ≠ 0 := fun h0 ↦ hne.symm (sub_eq_zero.mp ((WithLp.ofLp_eq_zero _).mp h0))
  set φ : ℝ → ℝ := fun t ↦ f (x + t • v)
  have hφ_cont : Continuous φ := hf.continuous.comp (by fun_prop)
  have hderiv1 : deriv φ = fun t : ℝ ↦ ⟪v, gradient f (x + t • v)⟫_ℝ :=
    funext fun t ↦ (hasDerivAt_comp_line_first_and_second hf x v t).1.deriv
  have hderiv2 : ∀ t : ℝ, 0 < (deriv^[2] φ) t := fun t ↦ by
    rw [Function.iterate_succ_apply', Function.iterate_one, hderiv1,
      (hasDerivAt_comp_line_first_and_second hf x v t).2.deriv]
    simpa only [star_trivial] using (hpos (x + t • v)).dotProduct_mulVec_pos hv
  have hsc := strictConvexOn_univ_of_deriv2_pos hφ_cont hderiv2
  have hline := hsc.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) zero_ne_one ha hb hab
  simp only [φ, smul_eq_mul, mul_zero, zero_add, mul_one, zero_smul, add_zero, one_smul] at hline
  have hcomb : x + b • v = a • x + b • y := by rw [show a = 1 - b by linarith]; dsimp [v]; module
  rwa [add_sub_cancel x y, hcomb] at hline

/-- For a strongly self-concordant function `f`, strict convexity on `Set.univ` forces
`hessianMat f x` to be positive definite at every point `x`. -/
theorem IsStronglySelfConcordant.posDef_hessianMat {f : EuclideanSpace ℝ ι → ℝ} {M : ℝ}
    (hf : IsStronglySelfConcordant f M) (hstrict : StrictConvexOn ℝ Set.univ f)
    (x : EuclideanSpace ℝ ι) : (hessianMat f x).PosDef := by
  have hpsd_x : (hessianMat f x).PosSemidef := posSemidef_hessianMat hf.contDiff hf.convexOn x
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd_x.isHermitian fun u hu ↦ ?_
  rw [star_trivial]
  refine lt_of_le_of_ne' (by simpa only [star_trivial] using hpsd_x.dotProduct_mulVec_nonneg u)
    fun h0 ↦ ?_
  set v : EuclideanSpace ℝ ι := WithLp.toLp 2 u
  have hv : v ≠ 0 := fun hv0 ↦ hu (by simpa [v] using congrArg WithLp.ofLp hv0)
  have hy0 : ∀ y : EuclideanSpace ℝ ι, v.ofLp ⬝ᵥ (hessianMat f y *ᵥ v.ofLp) = 0 := fun y ↦ by
    have hloew := hf.hessianMat_sub_le x y x x
    have hupper : 0 ≤ u ⬝ᵥ (((M * hessianLocalNorm f x (x - y)) • hessianMat f x -
        (hessianMat f y - hessianMat f x)) *ᵥ u) := by
      simpa only [star_trivial] using hloew.dotProduct_mulVec_nonneg u
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, h0, mul_zero, sub_zero, zero_sub, Right.nonneg_neg_iff] at hupper
    have hlower : 0 ≤ u ⬝ᵥ (hessianMat f y *ᵥ u) := by
      simpa only [star_trivial] using
        (posSemidef_hessianMat hf.contDiff hf.convexOn y).dotProduct_mulVec_nonneg u
    exact le_antisymm hupper hlower
  set φ : ℝ → ℝ := fun t ↦ f (x + t • v)
  set ψ : ℝ → ℝ := fun t ↦ ⟪v, gradient f (x + t • v)⟫_ℝ
  have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ 0 t := fun t ↦ by
    simpa only [hy0 (x + t • v)] using (hasDerivAt_comp_line_first_and_second hf.contDiff x v t).2
  have hψ_const : ∀ t : ℝ, ψ t = ψ 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun s ↦ (hψ_deriv s).differentiableAt)
      (fun s ↦ (hψ_deriv s).deriv) t 0
  have hlin_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ φ s - s * ψ 0) 0 t := fun t ↦ by
    have h1 : HasDerivAt φ (ψ t) t := (hasDerivAt_comp_line_first_and_second hf.contDiff x v t).1
    rw [hψ_const t] at h1
    simpa using h1.fun_sub ((hasDerivAt_id t).mul_const (ψ 0))
  have hφ_aff : ∀ t : ℝ, φ t = f x + t * ψ 0 := fun t ↦ by
    have h := is_const_of_deriv_eq_zero (fun s ↦ (hlin_deriv s).differentiableAt)
      (fun s ↦ (hlin_deriv s).deriv) t 0
    simp only [φ, zero_smul, add_zero, zero_mul, sub_zero] at h; linarith
  have hne : x ≠ x + v := fun heq ↦ hv (by simpa using heq.symm)
  have hmid := hstrict.2 (mem_univ x) (mem_univ (x + v)) hne
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (x + v) = x + (1 / 2 : ℝ) • v by module] at hmid
  simp only [smul_eq_mul] at hmid
  have hhalf := hφ_aff (1 / 2); have hone := hφ_aff 1
  simp only [φ, one_smul, one_mul] at hhalf hone; linarith

end CoreDefs

/-! ### Two-dimensional concrete benchmark witnesses -/

section Witnesses

/-- Canonical quadratic benchmark `(1 / 2) ‖x‖²` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def halfNormSq2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem halfNormSq2D_def (x : EuclideanSpace ℝ (Fin 2)) :
    halfNormSq2D x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := rfl

private lemma contDiff_halfNormSq2D : ContDiff ℝ ⊤ halfNormSq2D := by
  rw [funext halfNormSq2D_def]; exact contDiff_const.mul (contDiff_norm_sq ℝ)

private lemma fderiv_halfNormSq2D (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ halfNormSq2D x = toDual ℝ (EuclideanSpace ℝ (Fin 2)) x := by
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) = halfNormSq2D from
    funext fun y ↦ (halfNormSq2D_def y).symm] at h
  rw [h.fderiv]; ext v; simp [toDual_apply_apply]

@[simp] theorem gradient_halfNormSq2D (x : EuclideanSpace ℝ (Fin 2)) :
    gradient halfNormSq2D x = x :=
  (toDual ℝ (EuclideanSpace ℝ (Fin 2))).injective (by rw [toDual_gradient, fderiv_halfNormSq2D])

/-- The Hessian matrix of `halfNormSq2D` at every `x ∈ ℝ²` is the identity matrix `1`. -/
@[simp] theorem hessianMat_halfNormSq2D (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMat halfNormSq2D x = 1 := by
  have hop : TauCeti.hessianOperator halfNormSq2D x =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← TauCeti.fderiv_gradient, show gradient halfNormSq2D = fun y ↦ y from
      funext gradient_halfNormSq2D, fderiv_fun_id]
  rw [hessianMat_def, TauCeti.hessianMatrix_def, hop]; exact LinearMap.toMatrix_id _

/-- The local Hessian norm of `halfNormSq2D` coincides with the Euclidean norm `‖y‖`. -/
@[simp] theorem hessianLocalNorm_halfNormSq2D (x y : EuclideanSpace ℝ (Fin 2)) :
    hessianLocalNorm halfNormSq2D x y = ‖y‖ := by
  rw [hessianLocalNorm_def, hessianMat_halfNormSq2D, Matrix.one_mulVec,
    show y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
    Real.sqrt_sq (norm_nonneg y)]

/-- The dual Hessian norm of `halfNormSq2D` coincides with the Euclidean norm `‖y‖`. -/
@[simp] theorem hessianDualNorm_halfNormSq2D (x y : EuclideanSpace ℝ (Fin 2)) :
    hessianDualNorm halfNormSq2D x y = ‖y‖ := by
  rw [hessianDualNorm_def, hessianMat_halfNormSq2D, inv_one, Matrix.one_mulVec,
    show y.ofLp ⬝ᵥ y.ofLp = ‖y‖ ^ 2 by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial],
    Real.sqrt_sq (norm_nonneg y)]

/-- The Newton decrement of `halfNormSq2D` at `x` equals `‖x‖`. -/
@[simp] theorem newtonDecrement_halfNormSq2D (x : EuclideanSpace ℝ (Fin 2)) :
    newtonDecrement halfNormSq2D x = ‖x‖ := by
  rw [newtonDecrement_def, gradient_halfNormSq2D, hessianDualNorm_halfNormSq2D]

/-- Pure Newton's method on `halfNormSq2D` reaches the unique global minimizer `0` in one step from
every initial point `x ∈ ℝ²`. -/
@[simp] theorem pureNewtonStep_halfNormSq2D (x : EuclideanSpace ℝ (Fin 2)) :
    pureNewtonStep halfNormSq2D x = 0 := by
  rw [pureNewtonStep_def, hessianMat_halfNormSq2D, gradient_halfNormSq2D, inv_one,
    Matrix.one_mulVec, WithLp.toLp_ofLp, sub_self]

/-- `halfNormSq2D` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_halfNormSq2D : StrictConvexOn ℝ Set.univ halfNormSq2D :=
  strictConvexOn_univ_of_posDef_hessianMat (contDiff_halfNormSq2D.of_le le_top)
    fun x ↦ by rw [hessianMat_halfNormSq2D]; exact Matrix.PosDef.one

/-- `halfNormSq2D` is self-concordant with parameter `0`. -/
theorem isSelfConcordant_halfNormSq2D : IsSelfConcordant halfNormSq2D 0 := by
  refine ⟨le_rfl, contDiff_halfNormSq2D.of_le le_top, strictConvexOn_halfNormSq2D.convexOn,
    fun x u ↦ ?_⟩
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearEquiv.toContinuousLinearMap
  have hf1 : fderiv ℝ halfNormSq2D = ⇑L := funext fderiv_halfNormSq2D
  have h2 : iteratedFDeriv ℝ 2 halfNormSq2D = fun _ ↦ iteratedFDeriv ℝ 2 halfNormSq2D 0 := by
    ext y v; simp only [iteratedFDeriv_two_apply, hf1, L.fderiv]
  have h3 : iteratedFDeriv ℝ 3 halfNormSq2D x = 0 := by
    ext m; rw [iteratedFDeriv_succ_apply_left, h2, fderiv_const_apply]; simp
  simp [h3]

/-- `halfNormSq2D` is strongly self-concordant with parameter `1`. -/
theorem isStronglySelfConcordant_halfNormSq2D : IsStronglySelfConcordant halfNormSq2D 1 := by
  refine ⟨zero_lt_one, contDiff_halfNormSq2D.of_le le_top,
    strictConvexOn_halfNormSq2D.convexOn, fun x y z w ↦ ?_⟩
  rw [hessianMat_halfNormSq2D, hessianMat_halfNormSq2D, hessianMat_halfNormSq2D, sub_self,
    one_mul, hessianLocalNorm_halfNormSq2D, Matrix.nonneg_iff_posSemidef]
  exact Matrix.PosSemidef.one.smul (norm_nonneg _)

/-- The constant zero function on `ℝ²` is strongly self-concordant with parameter `1`. -/
theorem isStronglySelfConcordant_const_zero_fin_two :
    IsStronglySelfConcordant (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) 1 := by
  refine ⟨zero_lt_one, contDiff_const, convexOn_const 0 convex_univ, fun x y z w ↦ ?_⟩
  simp

/-- Sharpness of `StrictConvexOn` in `IsStronglySelfConcordant.posDef_hessianMat`: the constant
zero function on `ℝ²` is strongly self-concordant, yet its Hessian matrix is not positive
definite. -/
theorem not_posDef_hessianMat_const_zero_fin_two (x : EuclideanSpace ℝ (Fin 2)) :
    ¬ (hessianMat (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x).PosDef := by
  intro hpos
  have h0 : hessianMat (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) x 0 0 = 0 := by simp
  exact (hpos.diag_pos (i := 0)).ne' h0

end Witnesses

end Optimization
