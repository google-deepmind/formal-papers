module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Degenerate Lagrangians, Affine Reduction, and Schur Reduction

In Lean under standard Lean axioms, this module develops finite-dimensional degenerate Lagrangian
mechanics, kinetic Hessian matrices and Lagrangian constraints, affine second-order
integration-by-parts reduction, and the $2 \times 2$ Schur-complement constancy theorem for
coupled degenerate systems.

## Main declarations

- **Coordinate calculus & kinetic Hessian**: `Dynamics.coordPosPartial`,
  `Dynamics.coordVelPartial`, `Dynamics.canonicalMomenta`, `Dynamics.kineticMatrix`,
  `Dynamics.lagrangianResidual`, `Dynamics.isSymm_kineticMatrix`,
  `Dynamics.eulerLagrange_iff_kineticMatrix_mulVec`, `Dynamics.det_kineticMatrix_eq_zero_iff`,
  `Dynamics.dotProduct_lagrangianResidual_eq_zero_of_nullVec`,
  `Dynamics.hasDerivAt_legendreEnergy_along_fiber_eq_zero`.
- **Affine second-order & $2 \times 2$ Schur reduction**:
  `Dynamics.eq_linear_of_deriv_deriv_eq_zero`, `Dynamics.firstOrderScalarEL`,
  `Dynamics.secondOrderScalarEL`, `Dynamics.ibp_secondOrder_affine_action_eq`,
  `Dynamics.ibp_secondOrder_affine_eulerLagrange_eq`, `Dynamics.isSymm_fin_two_det_zero_cases`,
  `Dynamics.schur_complement_const_of_det_zero`,
  `Dynamics.hasDerivAt_partialLegendre_eq_zero_of_det_zero`,
  `Dynamics.degenerateCoupledLagrangian`.

## References

* Eleonora Svanberg, *Theories with higher-order time derivatives and the Ostrogradsky ghost*,
  arXiv:2211.14319 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Dynamics

open Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix

/-! ### Coordinate partial derivatives on `(Fin m → ℝ) × (Fin m → ℝ)` -/

section CoordPartials

variable {m : ℕ}

/-- The `i`-th position partial derivative $\partial F / \partial q_i(z)$ of a function
`F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ` at `z = (q, v)`. -/
noncomputable def coordPosPartial (i : Fin m)
    (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  deriv (fun s ↦ F (Function.update z.1 i s, z.2)) (z.1 i)

/-- Unfolding definition of `Dynamics.coordPosPartial`. -/
theorem coordPosPartial_def (i : Fin m) (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : coordPosPartial i F z =
      deriv (fun s ↦ F (Function.update z.1 i s, z.2)) (z.1 i) := rfl

/-- Evaluation formula for `Dynamics.coordPosPartial`. -/
@[simp, grind =]
theorem coordPosPartial_apply (i : Fin m) (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : coordPosPartial i F z =
      deriv (fun s ↦ F (Function.update z.1 i s, z.2)) (z.1 i) := rfl

/-- The `i`-th velocity/momentum partial derivative $\partial F / \partial v_i(z)$ of a function
`F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ` at `z = (q, v)`. -/
noncomputable def coordVelPartial (i : Fin m)
    (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) : ℝ :=
  deriv (fun s ↦ F (z.1, Function.update z.2 i s)) (z.2 i)

/-- Unfolding definition of `Dynamics.coordVelPartial`. -/
theorem coordVelPartial_def (i : Fin m) (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : coordVelPartial i F z =
      deriv (fun s ↦ F (z.1, Function.update z.2 i s)) (z.2 i) := rfl

/-- Evaluation formula for `Dynamics.coordVelPartial`. -/
@[simp, grind =]
theorem coordVelPartial_apply (i : Fin m) (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : coordVelPartial i F z =
      deriv (fun s ↦ F (z.1, Function.update z.2 i s)) (z.2 i) := rfl

private lemma hasDerivAt_posSlice (i : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    HasDerivAt (fun s : ℝ ↦ (Function.update z.1 i s, z.2)) (Pi.single i 1, 0) (z.1 i) := by
  simpa using (hasDerivAt_update z.1 i (z.1 i)).prodMk (hasDerivAt_const (z.1 i) z.2)

private lemma hasDerivAt_velSlice (i : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    HasDerivAt (fun s : ℝ ↦ (z.1, Function.update z.2 i s)) (0, Pi.single i 1) (z.2 i) := by
  simpa using (hasDerivAt_const (z.2 i) z.1).prodMk (hasDerivAt_update z.2 i (z.2 i))

/-- When `F` is Fréchet differentiable at `z`, `coordPosPartial i F z` equals the directional
derivative `fderiv ℝ F z (Pi.single i 1, 0)`. -/
theorem coordPosPartial_eq_fderiv {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : DifferentiableAt ℝ F z) (i : Fin m) :
    coordPosPartial i F z = fderiv ℝ F z (Pi.single i 1, 0) := by
  have h1 : (Function.update z.1 i (z.1 i), z.2) = z := by rw [Function.update_eq_self]
  have hF' : HasFDerivAt F (fderiv ℝ F z) (Function.update z.1 i (z.1 i), z.2) := by
    simpa only [h1] using hF.hasFDerivAt
  simpa only [coordPosPartial_apply, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hF'.comp_hasDerivAt (z.1 i) (hasDerivAt_posSlice i z)).deriv

/-- When `F` is Fréchet differentiable at `z`, `coordVelPartial i F z` equals the directional
derivative `fderiv ℝ F z (0, Pi.single i 1)`. -/
theorem coordVelPartial_eq_fderiv {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : DifferentiableAt ℝ F z) (i : Fin m) :
    coordVelPartial i F z = fderiv ℝ F z (0, Pi.single i 1) := by
  have h1 : (z.1, Function.update z.2 i (z.2 i)) = z := by rw [Function.update_eq_self]
  have hF' : HasFDerivAt F (fderiv ℝ F z) (z.1, Function.update z.2 i (z.2 i)) := by
    simpa only [h1] using hF.hasFDerivAt
  simpa only [coordVelPartial_apply, Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hF'.comp_hasDerivAt (z.2 i) (hasDerivAt_velSlice i z)).deriv

/-- Expansion of `fderiv ℝ F z v` in coordinate position and velocity partial derivatives when `F`
is Fréchet differentiable at `z`. -/
theorem fderiv_apply_eq_sum_coordPartials {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : DifferentiableAt ℝ F z)
    (v : (Fin m → ℝ) × (Fin m → ℝ)) :
    fderiv ℝ F z v =
      ∑ i : Fin m, coordPosPartial i F z * v.1 i +
        ∑ i : Fin m, coordVelPartial i F z * v.2 i := by
  have hv : v = (∑ i : Fin m, v.1 i • (Pi.single i (1 : ℝ), (0 : Fin m → ℝ))) +
      (∑ i : Fin m, v.2 i • ((0 : Fin m → ℝ), Pi.single i (1 : ℝ))) := by
    ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_add, map_sum, map_sum]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ ?_) (Finset.sum_congr rfl fun i _ ↦ ?_)
  · rw [map_smul, smul_eq_mul, coordPosPartial_eq_fderiv hF i, mul_comm]
  · rw [map_smul, smul_eq_mul, coordVelPartial_eq_fderiv hF i, mul_comm]

private lemma coordPosPartial_congr_eventuallyEq {F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (i : Fin m) (h : F =ᶠ[𝓝 z] G) :
    coordPosPartial i F z = coordPosPartial i G z := by
  have hcont := (hasDerivAt_posSlice i z).continuousAt
  rw [ContinuousAt, Function.update_eq_self] at hcont
  exact Filter.EventuallyEq.deriv_eq (hcont.eventually h)

private lemma coordVelPartial_congr_eventuallyEq {F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (i : Fin m) (h : F =ᶠ[𝓝 z] G) :
    coordVelPartial i F z = coordVelPartial i G z := by
  have hcont := (hasDerivAt_velSlice i z).continuousAt
  rw [ContinuousAt, Function.update_eq_self] at hcont
  exact Filter.EventuallyEq.deriv_eq (hcont.eventually h)

/-- Position partial derivatives of a constant function vanish. -/
theorem coordPosPartial_const (i : Fin m) (c : ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordPosPartial i (fun _ ↦ c) z = 0 := by simp [coordPosPartial_apply]

/-- Velocity partial derivatives of a constant function vanish. -/
theorem coordVelPartial_const (i : Fin m) (c : ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordVelPartial i (fun _ ↦ c) z = 0 := by simp [coordVelPartial_apply]

/-- Negation commutes unconditionally with `Dynamics.coordPosPartial`. -/
theorem coordPosPartial_neg (i : Fin m) (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordPosPartial i (fun w ↦ -F w) z = -coordPosPartial i F z := by
  simp only [coordPosPartial_apply, deriv.fun_neg]

/-- Negation commutes unconditionally with `Dynamics.coordVelPartial`. -/
theorem coordVelPartial_neg (i : Fin m) (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordVelPartial i (fun w ↦ -F w) z = -coordVelPartial i F z := by
  simp only [coordVelPartial_apply, deriv.fun_neg]

/-- Scalar multiplication commutes unconditionally with `Dynamics.coordPosPartial`. -/
theorem coordPosPartial_const_mul (i : Fin m) (c : ℝ) (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordPosPartial i (fun w ↦ c * F w) z = c * coordPosPartial i F z := by
  simp only [coordPosPartial_apply, deriv_const_mul_field]

/-- Scalar multiplication commutes unconditionally with `Dynamics.coordVelPartial`. -/
theorem coordVelPartial_const_mul (i : Fin m) (c : ℝ) (F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordVelPartial i (fun w ↦ c * F w) z = c * coordVelPartial i F z := by
  simp only [coordVelPartial_apply, deriv_const_mul_field]

/-- Additivity of `Dynamics.coordPosPartial` at a point where both summands are differentiable. -/
theorem coordPosPartial_add {F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (i : Fin m)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    coordPosPartial i (fun w ↦ F w + G w) z = coordPosPartial i F z + coordPosPartial i G z := by
  rw [coordPosPartial_eq_fderiv (hF.fun_add hG) i, coordPosPartial_eq_fderiv hF i,
    coordPosPartial_eq_fderiv hG i, fderiv_fun_add hF hG, add_apply]

/-- Additivity of `Dynamics.coordVelPartial` at a point where both summands are differentiable. -/
theorem coordVelPartial_add {F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (i : Fin m)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    coordVelPartial i (fun w ↦ F w + G w) z = coordVelPartial i F z + coordVelPartial i G z := by
  rw [coordVelPartial_eq_fderiv (hF.fun_add hG) i, coordVelPartial_eq_fderiv hF i,
    coordVelPartial_eq_fderiv hG i, fderiv_fun_add hF hG, add_apply]

/-- Subtraction rule for `Dynamics.coordPosPartial` for differentiable maps at `z`. -/
theorem coordPosPartial_sub {F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (i : Fin m)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    coordPosPartial i (fun w ↦ F w - G w) z = coordPosPartial i F z - coordPosPartial i G z := by
  rw [coordPosPartial_eq_fderiv (hF.fun_sub hG) i, coordPosPartial_eq_fderiv hF i,
    coordPosPartial_eq_fderiv hG i, fderiv_fun_sub hF hG, sub_apply]

/-- Subtraction rule for `Dynamics.coordVelPartial` for differentiable maps at `z`. -/
theorem coordVelPartial_sub {F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (i : Fin m)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    coordVelPartial i (fun w ↦ F w - G w) z = coordVelPartial i F z - coordVelPartial i G z := by
  rw [coordVelPartial_eq_fderiv (hF.fun_sub hG) i, coordVelPartial_eq_fderiv hF i,
    coordVelPartial_eq_fderiv hG i, fderiv_fun_sub hF hG, sub_apply]

/-- Finite-sum linearity of `Dynamics.coordPosPartial` for differentiable summands at `z`. -/
theorem coordPosPartial_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)} (i : Fin m)
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) z) :
    coordPosPartial i (fun w ↦ ∑ k ∈ s, F k w) z = ∑ k ∈ s, coordPosPartial i (F k) z := by
  rw [coordPosPartial_eq_fderiv (DifferentiableAt.fun_sum hF) i, fderiv_fun_sum hF, sum_apply]
  exact Finset.sum_congr rfl fun k hk ↦ (coordPosPartial_eq_fderiv (hF k hk) i).symm

/-- Finite-sum linearity of `Dynamics.coordVelPartial` for differentiable summands at `z`. -/
theorem coordVelPartial_finset_sum {ι : Type*} (s : Finset ι)
    {F : ι → (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {z : (Fin m → ℝ) × (Fin m → ℝ)} (i : Fin m)
    (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) z) :
    coordVelPartial i (fun w ↦ ∑ k ∈ s, F k w) z = ∑ k ∈ s, coordVelPartial i (F k) z := by
  rw [coordVelPartial_eq_fderiv (DifferentiableAt.fun_sum hF) i, fderiv_fun_sum hF, sum_apply]
  exact Finset.sum_congr rfl fun k hk ↦ (coordVelPartial_eq_fderiv (hF k hk) i).symm

/-- Leibniz product rule for `Dynamics.coordPosPartial` at a point where both factors are
differentiable. -/
theorem coordPosPartial_mul {F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (i : Fin m)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    coordPosPartial i (fun w ↦ F w * G w) z =
      coordPosPartial i F z * G z + F z * coordPosPartial i G z := by
  rw [coordPosPartial_eq_fderiv (hF.fun_mul hG) i, coordPosPartial_eq_fderiv hF i,
    coordPosPartial_eq_fderiv hG i, fderiv_fun_mul hF hG, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]; ring

/-- Leibniz product rule for `Dynamics.coordVelPartial` at a point where both factors are
differentiable. -/
theorem coordVelPartial_mul {F G : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (i : Fin m)
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    coordVelPartial i (fun w ↦ F w * G w) z =
      coordVelPartial i F z * G z + F z * coordVelPartial i G z := by
  rw [coordVelPartial_eq_fderiv (hF.fun_mul hG) i, coordVelPartial_eq_fderiv hF i,
    coordVelPartial_eq_fderiv hG i, fderiv_fun_mul hF hG, add_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul]; ring

/-- Position partial derivative of the `j`-th position coordinate projection. -/
theorem coordPosPartial_coordPos (i j : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordPosPartial i (fun w ↦ w.1 j) z = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [coordPosPartial_apply]
  · simp [coordPosPartial_apply, hij, Function.update_of_ne (Ne.symm hij)]

/-- Position partial derivative of the `j`-th velocity/momentum coordinate projection vanishes. -/
theorem coordPosPartial_coordVel (i j : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordPosPartial i (fun w ↦ w.2 j) z = 0 := by simp [coordPosPartial_apply]

/-- Velocity partial derivative of the `j`-th position coordinate projection vanishes. -/
theorem coordVelPartial_coordPos (i j : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordVelPartial i (fun w ↦ w.1 j) z = 0 := by simp [coordVelPartial_apply]

/-- Velocity partial derivative of the `j`-th velocity/momentum coordinate projection. -/
theorem coordVelPartial_coordVel (i j : Fin m) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordVelPartial i (fun w ↦ w.2 j) z = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp [coordVelPartial_apply]
  · simp [coordVelPartial_apply, hij, Function.update_of_ne (Ne.symm hij)]

private lemma coordPosPartial_eventuallyEq_fderiv {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ContDiffAt ℝ 2 F z) (j : Fin m) :
    coordPosPartial j F =ᶠ[𝓝 z] fun w ↦ fderiv ℝ F w (Pi.single j 1, 0) :=
  (hF.eventually (by simp)).mono fun _ hw ↦
    coordPosPartial_eq_fderiv (hw.differentiableAt (by norm_num)) j

private lemma coordVelPartial_eventuallyEq_fderiv {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ContDiffAt ℝ 2 F z) (j : Fin m) :
    coordVelPartial j F =ᶠ[𝓝 z] fun w ↦ fderiv ℝ F w (0, Pi.single j 1) :=
  (hF.eventually (by simp)).mono fun _ hw ↦
    coordVelPartial_eq_fderiv (hw.differentiableAt (by norm_num)) j

/-- First position partial derivatives of a `C^2` function at `z` are differentiable at `z`. -/
theorem differentiableAt_coordPosPartial {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ContDiffAt ℝ 2 F z) (j : Fin m) :
    DifferentiableAt ℝ (coordPosPartial j F) z :=
  (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (c := (Pi.single j 1, 0)))).congr_of_eventuallyEq
    (coordPosPartial_eventuallyEq_fderiv hF j)

/-- First velocity partial derivatives of a `C^2` function at `z` are differentiable at `z`. -/
theorem differentiableAt_coordVelPartial {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ContDiffAt ℝ 2 F z) (j : Fin m) :
    DifferentiableAt ℝ (coordVelPartial j F) z :=
  (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (c := (0, Pi.single j 1)))).congr_of_eventuallyEq
    (coordVelPartial_eventuallyEq_fderiv hF j)

private lemma coordPartial_fderiv_eval {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ContDiffAt ℝ 2 F z)
    (d e : (Fin m → ℝ) × (Fin m → ℝ)) :
    fderiv ℝ (fun w ↦ fderiv ℝ F w e) z d = fderiv ℝ (fderiv ℝ F) z d e := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ F) z :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  simpa only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    fderiv_const_apply, zero_apply, map_zero, zero_add] using
    congrArg (fun L ↦ L d) (fderiv_clm_apply hf' (differentiableAt_const (c := e)))

private lemma coordPosPartial_fderiv_eval {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ContDiffAt ℝ 2 F z)
    (i : Fin m) (e : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordPosPartial i (fun w ↦ fderiv ℝ F w e) z =
      fderiv ℝ (fderiv ℝ F) z (Pi.single i 1, 0) e := by
  rw [coordPosPartial_eq_fderiv (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).clm_apply (differentiableAt_const (c := e))) i, coordPartial_fderiv_eval hF]

private lemma coordVelPartial_fderiv_eval {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ContDiffAt ℝ 2 F z)
    (i : Fin m) (e : (Fin m → ℝ) × (Fin m → ℝ)) :
    coordVelPartial i (fun w ↦ fderiv ℝ F w e) z =
      fderiv ℝ (fderiv ℝ F) z (0, Pi.single i 1) e := by
  rw [coordVelPartial_eq_fderiv (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero).clm_apply (differentiableAt_const (c := e))) i, coordPartial_fderiv_eval hF]

/-- Clairaut–Schwarz symmetry of mixed position second partial derivatives for `C^2` functions. -/
theorem coordPosPartial_comm {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ContDiffAt ℝ 2 F z) (i j : Fin m) :
    coordPosPartial i (coordPosPartial j F) z = coordPosPartial j (coordPosPartial i F) z := by
  rw [coordPosPartial_congr_eventuallyEq i (coordPosPartial_eventuallyEq_fderiv hF j),
    coordPosPartial_congr_eventuallyEq j (coordPosPartial_eventuallyEq_fderiv hF i),
    coordPosPartial_fderiv_eval hF i _, coordPosPartial_fderiv_eval hF j _]
  exact (hF.isSymmSndFDerivAt (by simp)).eq _ _

/-- Clairaut–Schwarz symmetry of mixed velocity second partial derivatives for `C^2` functions. -/
theorem coordVelPartial_comm {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ContDiffAt ℝ 2 F z) (i j : Fin m) :
    coordVelPartial i (coordVelPartial j F) z = coordVelPartial j (coordVelPartial i F) z := by
  rw [coordVelPartial_congr_eventuallyEq i (coordVelPartial_eventuallyEq_fderiv hF j),
    coordVelPartial_congr_eventuallyEq j (coordVelPartial_eventuallyEq_fderiv hF i),
    coordVelPartial_fderiv_eval hF i _, coordVelPartial_fderiv_eval hF j _]
  exact (hF.isSymmSndFDerivAt (by simp)).eq _ _

/-- Clairaut–Schwarz symmetry of mixed position–velocity second partial derivatives for `C^2`
functions. -/
theorem coordPosPartial_coordVel_comm {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hF : ContDiffAt ℝ 2 F z) (i j : Fin m) :
    coordPosPartial i (coordVelPartial j F) z = coordVelPartial j (coordPosPartial i F) z := by
  rw [coordPosPartial_congr_eventuallyEq i (coordVelPartial_eventuallyEq_fderiv hF j),
    coordVelPartial_congr_eventuallyEq j (coordPosPartial_eventuallyEq_fderiv hF i),
    coordPosPartial_fderiv_eval hF i _, coordVelPartial_fderiv_eval hF j _]
  exact (hF.isSymmSndFDerivAt (by simp)).eq _ _

end CoordPartials

/-! ### Canonical momenta, kinetic Hessian matrix, and Lagrangian constraints -/

section KineticMatrix

variable {m : ℕ}

/-- The canonical conjugate momenta $p_i(q, v) = \partial L / \partial v_i(q, v)$ of a first-order
Lagrangian `L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ` at `z = (q, v)`. -/
noncomputable def canonicalMomenta (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : Fin m → ℝ := fun i ↦ coordVelPartial i L z

/-- Unfolding definition of `Dynamics.canonicalMomenta`. -/
theorem canonicalMomenta_def (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    canonicalMomenta L z = fun i ↦ coordVelPartial i L z := rfl

/-- Evaluation formula for `Dynamics.canonicalMomenta`. -/
@[simp, grind =]
theorem canonicalMomenta_apply (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) :
    canonicalMomenta L z i = coordVelPartial i L z := rfl

/-- The kinetic Hessian matrix $K_{ij}(q, v) = \partial^2 L / (\partial v_j \partial v_i)(q, v)$
of a first-order Lagrangian `L` at `z = (q, v)`. -/
noncomputable def kineticMatrix (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ coordVelPartial j (coordVelPartial i L) z

/-- Unfolding definition of `Dynamics.kineticMatrix`. -/
theorem kineticMatrix_def (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ) (z : (Fin m → ℝ) × (Fin m → ℝ)) :
    kineticMatrix L z = fun i j ↦ coordVelPartial j (coordVelPartial i L) z := rfl

/-- Entrywise evaluation formula for `Dynamics.kineticMatrix`. -/
@[simp, grind =]
theorem kineticMatrix_apply (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) (i j : Fin m) :
    kineticMatrix L z i j = coordVelPartial j (coordVelPartial i L) z := rfl

/-- The Lagrangian residual vector
$M_i(q, v) = \partial L / \partial q_i(q, v)
  - \sum_j (\partial^2 L / (\partial q_j \partial v_i))(q, v)\,v_j$
appearing in the expanded Euler–Lagrange equations $K(q, \dot{q})\,\ddot{q} = M(q, \dot{q})$. -/
noncomputable def lagrangianResidual (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : Fin m → ℝ :=
  fun i ↦ coordPosPartial i L z - ∑ j : Fin m, coordPosPartial j (coordVelPartial i L) z * z.2 j

/-- Unfolding definition of `Dynamics.lagrangianResidual`. -/
theorem lagrangianResidual_def (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : lagrangianResidual L z = fun i ↦
      coordPosPartial i L z - ∑ j : Fin m, coordPosPartial j (coordVelPartial i L) z * z.2 j := rfl

/-- Entrywise evaluation formula for `Dynamics.lagrangianResidual`. -/
@[simp, grind =]
theorem lagrangianResidual_apply (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) (i : Fin m) : lagrangianResidual L z i =
      coordPosPartial i L z - ∑ j : Fin m, coordPosPartial j (coordVelPartial i L) z * z.2 j := rfl

/-- Symmetry of the kinetic Hessian matrix `kineticMatrix L z` when `L` is `C^2` at `z`. -/
theorem isSymm_kineticMatrix {L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {z : (Fin m → ℝ) × (Fin m → ℝ)} (hL : ContDiffAt ℝ 2 L z) :
    (kineticMatrix L z).IsSymm := by ext i j; exact coordVelPartial_comm hL i j

private lemma differentiableAt_deriv_of_contDiffAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {q : ℝ → E} {t : ℝ} (hq : ContDiffAt ℝ 2 q t) :
    DifferentiableAt ℝ (deriv q) t :=
  ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
    (differentiableAt_const (c := (1 : ℝ)))

private lemma deriv_comp_curve {F : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {q : ℝ → Fin m → ℝ} {t : ℝ} (hF : DifferentiableAt ℝ F (q t, deriv q t))
    (hq : ContDiffAt ℝ 2 q t) :
    deriv (fun s ↦ F (q s, deriv q s)) t =
      ∑ j : Fin m, coordPosPartial j F (q t, deriv q t) * deriv q t j +
        ∑ j : Fin m, coordVelPartial j F (q t, deriv q t) * deriv (deriv q) t j := by
  have hcomp : HasDerivAt (fun s ↦ F (q s, deriv q s))
      (fderiv ℝ F (q t, deriv q t) (deriv q t, deriv (deriv q) t)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hF.hasFDerivAt.comp_hasDerivAt t ((hq.differentiableAt (by norm_num)).hasDerivAt.prodMk
        (differentiableAt_deriv_of_contDiffAt hq).hasDerivAt)
  rw [hcomp.deriv, fderiv_apply_eq_sum_coordPartials hF]

/-- Along a `C^2` curve `q : ℝ → (Fin m → ℝ)` and `C^2` Lagrangian `L`, the first-order
Euler–Lagrange equations hold at `t` if and only if
`K(q(t), \dot{q}(t))\,\ddot{q}(t) = M(q(t), \dot{q}(t))`. -/
theorem eulerLagrange_iff_kineticMatrix_mulVec {L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ}
    {q : ℝ → Fin m → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (q t, deriv q t)) (hq : ContDiffAt ℝ 2 q t) :
    (∀ i : Fin m, deriv (fun s ↦ coordVelPartial i L (q s, deriv q s)) t =
      coordPosPartial i L (q t, deriv q t)) ↔
    (kineticMatrix L (q t, deriv q t)).mulVec (deriv (deriv q) t) =
      lagrangianResidual L (q t, deriv q t) := by
  have hexp : ∀ i : Fin m, deriv (fun s ↦ coordVelPartial i L (q s, deriv q s)) t =
      ∑ j : Fin m, coordPosPartial j (coordVelPartial i L) (q t, deriv q t) * deriv q t j +
        (kineticMatrix L (q t, deriv q t)).mulVec (deriv (deriv q) t) i := fun i ↦ by
    rw [deriv_comp_curve (differentiableAt_coordVelPartial hL i) hq]; rfl
  refine ⟨fun hEL ↦ funext fun i ↦ ?_, fun hmat i ↦ ?_⟩
  · have hi := hEL i; rw [hexp i] at hi; rw [lagrangianResidual_apply]; linarith
  · rw [hexp i]; have hi := congrFun hmat i; rw [lagrangianResidual_apply] at hi; linarith

/-- Determinant criterion for kinetic-matrix degeneracy: `det K(z) = 0` if and only if `K(z)` has a
nonzero right null vector `Y`. -/
theorem det_kineticMatrix_eq_zero_iff (L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ)
    (z : (Fin m → ℝ) × (Fin m → ℝ)) : (kineticMatrix L z).det = 0 ↔
      ∃ Y : Fin m → ℝ, Y ≠ 0 ∧ (kineticMatrix L z).mulVec Y = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.symm

/-- Along any `C^2` Euler–Lagrange trajectory of a `C^2` Lagrangian `L`, every null vector `Y` of
the kinetic matrix is orthogonal to the Lagrangian residual vector `lagrangianResidual L`. -/
theorem dotProduct_lagrangianResidual_eq_zero_of_nullVec
    {L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {q : ℝ → Fin m → ℝ} {t : ℝ}
    (hL : ContDiffAt ℝ 2 L (q t, deriv q t)) (hq : ContDiffAt ℝ 2 q t)
    (hEL : ∀ i : Fin m, deriv (fun s ↦ coordVelPartial i L (q s, deriv q s)) t =
      coordPosPartial i L (q t, deriv q t))
    {Y : Fin m → ℝ} (hY : (kineticMatrix L (q t, deriv q t)).mulVec Y = 0) :
    dotProduct Y (lagrangianResidual L (q t, deriv q t)) = 0 := by
  rw [← (eulerLagrange_iff_kineticMatrix_mulVec hL hq).mp hEL, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, (isSymm_kineticMatrix hL).eq, hY, zero_dotProduct]

/-- Along a differentiable fiber `v : ℝ → (Fin m → ℝ)` of constant canonical momentum
`canonicalMomenta L (q, v r) = p₀` near `s`, the Legendre energy `p₀ · v(r) - L(q, v(r))` has
vanishing derivative at `s`. -/
theorem hasDerivAt_legendreEnergy_along_fiber_eq_zero
    {L : (Fin m → ℝ) × (Fin m → ℝ) → ℝ} {q p₀ : Fin m → ℝ} {v : ℝ → Fin m → ℝ} {s : ℝ}
    (hv : DifferentiableAt ℝ v s) (hL : DifferentiableAt ℝ L (q, v s))
    (hp : ∀ᶠ r in 𝓝 s, canonicalMomenta L (q, v r) = p₀) :
    HasDerivAt (fun r ↦ dotProduct p₀ (v r) - L (q, v r)) 0 s := by
  have h1 : HasDerivAt (fun r ↦ dotProduct p₀ (v r)) (dotProduct p₀ (deriv v s)) s := by
    simpa only [dotProduct] using HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦
      (hasDerivAt_pi.mp hv.hasDerivAt i).const_mul (p₀ i)
  have h2 : HasDerivAt (fun r ↦ L (q, v r)) (dotProduct p₀ (deriv v s)) s := by
    have hcomp : HasDerivAt (fun r ↦ L (q, v r)) (fderiv ℝ L (q, v s) (0, deriv v s)) s := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
        hL.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s q).prodMk hv.hasDerivAt)
    convert hcomp using 1
    rw [fderiv_apply_eq_sum_coordPartials hL]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← congrFun hp.self_of_nhds i, canonicalMomenta_apply]
  simpa only [sub_self] using h1.fun_sub h2

end KineticMatrix

/-! ### Affine second-order integration-by-parts reduction -/

section AffineReduction

/-- Any `C^2` function `f : ℝ → ℝ` with identically vanishing second derivative is affine-linear:
`f(u) = u * f'(0) + f(0)`. -/
theorem eq_linear_of_deriv_deriv_eq_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hf'' : ∀ u : ℝ, deriv (deriv f) u = 0) : ∀ u : ℝ, f u = u * deriv f 0 + f 0 := by
  have hf_diff := hf.differentiable (by norm_num)
  let g : ℝ → ℝ := fun u ↦ f u - (u * deriv f 0 + f 0)
  have hg_diff : Differentiable ℝ g :=
    hf_diff.sub ((differentiable_id.mul_const (deriv f 0)).add (differentiable_const (f 0)))
  have hg_deriv : ∀ u : ℝ, deriv g u = 0 := fun u ↦ by
    have hd : HasDerivAt g (deriv f u - (1 * deriv f 0 + 0)) u :=
      (hf_diff u).hasDerivAt.sub (((hasDerivAt_id u).mul_const (deriv f 0)).add
        (hasDerivAt_const u (f 0)))
    rw [hd.deriv, is_const_of_deriv_eq_zero hf.differentiable_deriv_two hf'' u 0]; ring
  intro u
  have hu := is_const_of_deriv_eq_zero hg_diff hg_deriv u 0
  dsimp only [g] at hu
  linarith

/-- First-order scalar Euler–Lagrange operator $\partial_q L(\dot{\phi}(t), \phi(t)) -
\frac{\mathrm{d}}{\mathrm{d}t}\partial_v L(\dot{\phi}(t), \phi(t))$ for `L : ℝ × ℝ → ℝ`
evaluated on `(v, q)`. -/
noncomputable def firstOrderScalarEL (L : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ L (deriv φ t, s)) (φ t) -
    deriv (fun s ↦ deriv (fun u ↦ L (u, φ s)) (deriv φ s)) t

/-- Unfolding definition of `Dynamics.firstOrderScalarEL`. -/
theorem firstOrderScalarEL_def (L : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    firstOrderScalarEL L φ t = deriv (fun s ↦ L (deriv φ t, s)) (φ t) -
      deriv (fun s ↦ deriv (fun u ↦ L (u, φ s)) (deriv φ s)) t := rfl

/-- Evaluation formula for `Dynamics.firstOrderScalarEL`. -/
@[simp, grind =]
theorem firstOrderScalarEL_apply (L : ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    firstOrderScalarEL L φ t = deriv (fun s ↦ L (deriv φ t, s)) (φ t) -
      deriv (fun s ↦ deriv (fun u ↦ L (u, φ s)) (deriv φ s)) t := rfl

/-- Second-order scalar Euler–Lagrange operator $\partial_q L - \frac{\mathrm{d}}{\mathrm{d}t}
\partial_{\dot{q}} L + \frac{\mathrm{d}^2}{\mathrm{d}t^2} \partial_{\ddot{q}} L$ for
`L : ℝ × ℝ × ℝ → ℝ` evaluated on `(q'', q', q)`. -/
noncomputable def secondOrderScalarEL (L : ℝ × ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (fun s ↦ L (deriv (deriv φ) t, deriv φ t, s)) (φ t) -
    deriv (fun s ↦ deriv (fun u ↦ L (deriv (deriv φ) s, u, φ s)) (deriv φ s)) t +
    deriv (deriv (fun s ↦ deriv (fun w ↦ L (w, deriv φ s, φ s)) (deriv (deriv φ) s))) t

/-- Unfolding definition of `Dynamics.secondOrderScalarEL`. -/
theorem secondOrderScalarEL_def (L : ℝ × ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    secondOrderScalarEL L φ t = deriv (fun s ↦ L (deriv (deriv φ) t, deriv φ t, s)) (φ t) -
      deriv (fun s ↦ deriv (fun u ↦ L (deriv (deriv φ) s, u, φ s)) (deriv φ s)) t +
      deriv (deriv (fun s ↦ deriv (fun w ↦ L (w, deriv φ s, φ s)) (deriv (deriv φ) s))) t := rfl

/-- Evaluation formula for `Dynamics.secondOrderScalarEL`. -/
@[simp, grind =]
theorem secondOrderScalarEL_apply (L : ℝ × ℝ × ℝ → ℝ) (φ : ℝ → ℝ) (t : ℝ) :
    secondOrderScalarEL L φ t = deriv (fun s ↦ L (deriv (deriv φ) t, deriv φ t, s)) (φ t) -
      deriv (fun s ↦ deriv (fun u ↦ L (deriv (deriv φ) s, u, φ s)) (deriv φ s)) t +
      deriv (deriv (fun s ↦ deriv (fun w ↦ L (w, deriv φ s, φ s)) (deriv (deriv φ) s))) t := rfl

private lemma contDiff_antideriv_fst {L₀ : ℝ × ℝ → ℝ} {n : ℕ∞} (hL₀ : ContDiff ℝ n L₀) :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.1, L₀ (u, p.2)) := by
  have heq : (fun p : ℝ × ℝ ↦ ∫ u in (0 : ℝ)..p.1, L₀ (u, p.2)) =
      fun p : ℝ × ℝ ↦ p.1 * ∫ s in (0 : ℝ)..(1 : ℝ), L₀ (s * p.1, p.2) := by
    ext p; simpa only [smul_eq_mul, zero_mul, one_mul] using
      (intervalIntegral.smul_integral_comp_mul_right (fun u ↦ L₀ (u, p.2)) p.1
        (a := 0) (b := 1)).symm
  rw [heq]; exact contDiff_fst.mul
    (hL₀.comp ((contDiff_snd.mul (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst))).parametric_intervalIntegral

private lemma deriv_fst_pair_eq_fderiv {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    deriv (fun u ↦ F (u, p.2)) p.1 = fderiv ℝ F p (1, 0) := by
  have hu : HasDerivAt (fun u : ℝ ↦ (u, p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hF.hasFDerivAt.comp_hasDerivAt p.1 hu).deriv

private lemma deriv_snd_pair_eq_fderiv {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    deriv (fun w ↦ F (p.1, w)) p.2 = fderiv ℝ F p (0, 1) := by
  have hq : HasDerivAt (fun w : ℝ ↦ (p.1, w)) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hF.hasFDerivAt.comp_hasDerivAt p.2 hq).deriv

private lemma hasDerivAt_comp_pair_real {F : ℝ × ℝ → ℝ} {v q : ℝ → ℝ} {t : ℝ}
    (hF : DifferentiableAt ℝ F (v t, q t))
    (hv : DifferentiableAt ℝ v t) (hq : DifferentiableAt ℝ q t) :
    HasDerivAt (fun s : ℝ ↦ F (v s, q s))
      (deriv (fun u ↦ F (u, q t)) (v t) * deriv v t +
        deriv (fun w ↦ F (v t, w)) (q t) * deriv q t) t := by
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (v s, q s))
      (fderiv ℝ F (v t, q t) (deriv v t, deriv q t)) t := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      hF.hasFDerivAt.comp_hasDerivAt t (hv.hasDerivAt.prodMk hq.hasDerivAt)
  convert hcomp using 1
  have hvec : (deriv v t, deriv q t) =
      deriv v t • ((1 : ℝ), (0 : ℝ)) + deriv q t • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_rhs =>
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
      ← deriv_fst_pair_eq_fderiv hF, ← deriv_snd_pair_eq_fderiv hF]
  ring

private lemma deriv_fst_antideriv {L₀ : ℝ × ℝ → ℝ} (hL₀ : Continuous L₀) (v q : ℝ) :
    deriv (fun u ↦ ∫ w in (0 : ℝ)..u, L₀ (w, q)) v = L₀ (v, q) := by
  have hcont : Continuous (fun w : ℝ ↦ L₀ (w, q)) :=
    hL₀.comp (continuous_id.prodMk continuous_const)
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 v)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 v)) hcont.continuousAt).deriv

/-- Action reduction identity for an affine second-order Lagrangian
$L(\ddot{\phi}, \dot{\phi}, \phi) = \ddot{\phi}\,L_0(\dot{\phi}, \phi) + L_2(\dot{\phi}, \phi)$:
integrating by parts via $L_1(v, q) = \int_0^v L_0(u, q)\,\mathrm{d}u$ reduces the action to the
first-order Lagrangian $L_{\mathrm{red}}(v, q) = L_2(v, q) - v\,\partial_q L_1(v, q)$ up to
boundary terms. -/
theorem ibp_secondOrder_affine_action_eq {L₀ L₂ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} (a b : ℝ)
    (hL₀ : ContDiff ℝ 1 L₀) (hL₂ : Continuous L₂) (hφ : ContDiff ℝ 2 φ) :
    let L₁ : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.1, L₀ (u, p.2)
    ∫ t in a..b, (deriv (deriv φ) t * L₀ (deriv φ t, φ t) + L₂ (deriv φ t, φ t)) =
      (∫ t in a..b, (L₂ (deriv φ t, φ t) -
          deriv φ t * deriv (fun s ↦ L₁ (deriv φ t, s)) (φ t))) +
        L₁ (deriv φ b, φ b) - L₁ (deriv φ a, φ a) := by
  intro L₁
  have hL₁_cd := contDiff_antideriv_fst (n := (1 : ℕ∞)) hL₀
  have hL₁_diff := hL₁_cd.differentiable one_ne_zero
  have hφ1 := hφ.differentiable (by norm_num)
  have hφ2 := hφ.differentiable_deriv_two
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun s ↦ L₁ (deriv φ s, φ s))
      (deriv (deriv φ) t * L₀ (deriv φ t, φ t) +
        deriv φ t * deriv (fun s ↦ L₁ (deriv φ t, s)) (φ t)) t := fun t _ ↦ by
    have hd := hasDerivAt_comp_pair_real (hL₁_diff (deriv φ t, φ t)) (hφ2 t) (hφ1 t)
    convert hd using 1; rw [deriv_fst_antideriv hL₀.continuous (deriv φ t) (φ t)]; ring
  have hcont_dq : Continuous (fun p : ℝ × ℝ ↦ deriv (fun s ↦ L₁ (p.1, s)) p.2) := by
    rw [show (fun p : ℝ × ℝ ↦ deriv (fun s ↦ L₁ (p.1, s)) p.2) =
        fun p : ℝ × ℝ ↦ fderiv ℝ L₁ p (0, 1) from
      funext fun p ↦ deriv_snd_pair_eq_fderiv (hL₁_diff p)]
    exact (hL₁_cd.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hint_ibp : IntervalIntegrable (fun t ↦ deriv (deriv φ) t * L₀ (deriv φ t, φ t) +
      deriv φ t * deriv (fun s ↦ L₁ (deriv φ t, s)) (φ t)) volume a b :=
    Continuous.intervalIntegrable (((hφ.deriv' (n := 1)).continuous_deriv le_rfl |>.mul
        (hL₀.continuous.comp (hφ2.continuous.prodMk hφ1.continuous))).add
      (hφ2.continuous.mul (hcont_dq.comp (hφ2.continuous.prodMk hφ1.continuous)))) a b
  have hint_red : IntervalIntegrable (fun t ↦ L₂ (deriv φ t, φ t) -
      deriv φ t * deriv (fun s ↦ L₁ (deriv φ t, s)) (φ t)) volume a b :=
    Continuous.intervalIntegrable ((hL₂.comp (hφ2.continuous.prodMk hφ1.continuous)).sub
      (hφ2.continuous.mul (hcont_dq.comp (hφ2.continuous.prodMk hφ1.continuous)))) a b
  have hadd := intervalIntegral.integral_add hint_ibp hint_red
  rw [show (fun t ↦ (deriv (deriv φ) t * L₀ (deriv φ t, φ t) +
        deriv φ t * deriv (fun s ↦ L₁ (deriv φ t, s)) (φ t)) +
      (L₂ (deriv φ t, φ t) - deriv φ t * deriv (fun s ↦ L₁ (deriv φ t, s)) (φ t))) =
      fun t ↦ deriv (deriv φ) t * L₀ (deriv φ t, φ t) + L₂ (deriv φ t, φ t) from
      funext fun t ↦ by ring,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ibp] at hadd
  rw [hadd, add_sub_assoc, add_comm]

private lemma deriv_snd_antideriv_eq {L₀ : ℝ × ℝ → ℝ} (hL₀ : ContDiff ℝ 1 L₀) (v q : ℝ) :
    deriv (fun s ↦ ∫ u in (0 : ℝ)..v, L₀ (u, s)) q =
      ∫ u in (0 : ℝ)..v, deriv (fun s ↦ L₀ (u, s)) q := by
  have hF : ContDiffOn ℝ 1 (Function.uncurry fun s u ↦ L₀ (u, s)) (Set.univ ×ˢ Set.uIcc 0 v) :=
    (hL₀.comp (contDiff_snd.prodMk contDiff_fst)).contDiffOn
  have hd : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..v, L₀ (u, s))
      ((∫ u in (0 : ℝ)..v, fderiv ℝ (fun s ↦ L₀ (u, s)) q) 1) q :=
    (intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      Filter.univ_mem hF (x₀ := q)).hasDerivAt
  rw [hd.deriv]
  have hcont : Continuous (fun u : ℝ ↦ fderiv ℝ (fun s ↦ L₀ (u, s)) q) := by
    have heq : (fun u : ℝ ↦ fderiv ℝ (fun s ↦ L₀ (u, s)) q) =
        fun u : ℝ ↦ (fderiv ℝ L₀ (u, q)).comp (ContinuousLinearMap.inr ℝ ℝ ℝ) := by
      ext u
      have hinr : HasFDerivAt (fun s : ℝ ↦ (u, s)) (ContinuousLinearMap.inr ℝ ℝ ℝ) q :=
        (hasFDerivAt_const u q).prodMk (hasFDerivAt_id q)
      exact congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
        ((hL₀.differentiable one_ne_zero (u, q)).hasFDerivAt.comp q hinr).fderiv
    rw [heq]; exact ((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip
      (ContinuousLinearMap.inr ℝ ℝ ℝ)).continuous.comp
      ((hL₀.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const))
  let ev : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  exact (ev.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 v)).symm

private lemma contDiff_fst_pair {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun u ↦ F (u, p.2)) p.1) =
    fun p : ℝ × ℝ ↦ fderiv ℝ F p (1, 0) from
    funext fun p ↦ deriv_fst_pair_eq_fderiv (hF.differentiable (by norm_num) p)]
  exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_snd_pair {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ deriv (fun w ↦ F (p.1, w)) p.2) := by
  rw [show (fun p : ℝ × ℝ ↦ deriv (fun w ↦ F (p.1, w)) p.2) =
    fun p : ℝ × ℝ ↦ fderiv ℝ F p (0, 1) from
    funext fun p ↦ deriv_snd_pair_eq_fderiv (hF.differentiable (by norm_num) p)]
  exact (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma diffAt_fst_slice {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (a b : ℝ) :
    DifferentiableAt ℝ (fun u ↦ F (u, b)) a :=
  (hF (a, b)).comp a (differentiableAt_id.prodMk (differentiableAt_const _))

private lemma diffAt_snd_slice {F : ℝ × ℝ → ℝ} (hF : Differentiable ℝ F) (a b : ℝ) :
    DifferentiableAt ℝ (fun s ↦ F (a, s)) b :=
  (hF (a, b)).comp b ((differentiableAt_const _).prodMk differentiableAt_id)

/-- Pointwise Euler–Lagrange reduction for an affine second-order Lagrangian
$L(\ddot{\phi}, \dot{\phi}, \phi) = \ddot{\phi}\,L_0(\dot{\phi}, \phi) + L_2(\dot{\phi}, \phi)$:
its second-order Euler–Lagrange expression coincides identically with the first-order
Euler–Lagrange expression of $L_{\mathrm{red}}(v, q) = L_2(v, q) - v\,\partial_q L_1(v, q)$. -/
theorem ibp_secondOrder_affine_eulerLagrange_eq {L₀ L₂ : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} (t : ℝ)
    (hL₀ : ContDiff ℝ 2 L₀) (hL₂ : ContDiff ℝ 2 L₂) (hφ : ContDiff ℝ 3 φ) :
    let L₁ : ℝ × ℝ → ℝ := fun p ↦ ∫ u in (0 : ℝ)..p.1, L₀ (u, p.2)
    secondOrderScalarEL (fun p ↦ p.1 * L₀ p.2 + L₂ p.2) φ t =
      firstOrderScalarEL (fun p ↦ L₂ p - p.1 * deriv (fun s ↦ L₁ (p.1, s)) p.2) φ t := by
  intro L₁
  let L₁_q : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ L₁ (p.1, s)) p.2
  let L₀_q : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ L₀ (p.1, s)) p.2
  let L₀_v : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ L₀ (u, p.2)) p.1
  let L₂_q : ℝ × ℝ → ℝ := fun p ↦ deriv (fun s ↦ L₂ (p.1, s)) p.2
  let L₂_v : ℝ × ℝ → ℝ := fun p ↦ deriv (fun u ↦ L₂ (u, p.2)) p.1
  have hL₁_q_d := (contDiff_snd_pair (contDiff_antideriv_fst (n := (2 : ℕ∞)) hL₀)).differentiable
    one_ne_zero
  have hL₀_q_d := (contDiff_snd_pair hL₀).differentiable one_ne_zero
  have hL₀_v_d := (contDiff_fst_pair hL₀).differentiable one_ne_zero
  have hL₂_v_d := (contDiff_fst_pair hL₂).differentiable one_ne_zero
  have hL₀_d := hL₀.differentiable (by norm_num)
  have hL₂_d := hL₂.differentiable (by norm_num)
  have hφ0 := hφ.differentiable (by norm_num)
  have hφ1_cd := hφ.deriv' (n := 2)
  have hφ1 := hφ1_cd.differentiable (by norm_num)
  have hφ2 := hφ1_cd.differentiable_deriv_two
  have hmixed : ∀ u q : ℝ, deriv (fun w ↦ L₁_q (w, q)) u = L₀_q (u, q) := fun u q ↦ by
    rw [show (fun w ↦ L₁_q (w, q)) = fun w ↦ ∫ r in (0 : ℝ)..w, L₀_q (r, q) from
      funext fun w ↦ deriv_snd_antideriv_eq (hL₀.of_le (by norm_num)) w q]
    exact deriv_fst_antideriv hL₀_q_d.continuous u q
  have hEL2_q : deriv (fun s ↦ deriv (deriv φ) t * L₀ (deriv φ t, s) + L₂ (deriv φ t, s)) (φ t) =
      deriv (deriv φ) t * L₀_q (deriv φ t, φ t) + L₂_q (deriv φ t, φ t) :=
    (((diffAt_snd_slice hL₀_d (deriv φ t) (φ t)).hasDerivAt.const_mul (deriv (deriv φ) t)).add
      (diffAt_snd_slice hL₂_d (deriv φ t) (φ t)).hasDerivAt).deriv
  have hEL2_v_fn : (fun s ↦ deriv (fun u ↦ deriv (deriv φ) s * L₀ (u, φ s) + L₂ (u, φ s))
      (deriv φ s)) = fun s ↦ deriv (deriv φ) s * L₀_v (deriv φ s, φ s) + L₂_v (deriv φ s, φ s) :=
    funext fun s ↦ (((diffAt_fst_slice hL₀_d (deriv φ s) (φ s)).hasDerivAt.const_mul
      (deriv (deriv φ) s)).add (diffAt_fst_slice hL₂_d (deriv φ s) (φ s)).hasDerivAt).deriv
  have hEL2_a_fn : (fun s ↦ deriv (fun w ↦ w * L₀ (deriv φ s, φ s) + L₂ (deriv φ s, φ s))
      (deriv (deriv φ) s)) = fun s ↦ L₀ (deriv φ s, φ s) := by ext s; simp
  have hL₀_deriv_fn : deriv (fun s ↦ L₀ (deriv φ s, φ s)) =
      fun s ↦ deriv (deriv φ) s * L₀_v (deriv φ s, φ s) + deriv φ s * L₀_q (deriv φ s, φ s) :=
    funext fun s ↦ by
      rw [(hasDerivAt_comp_pair_real (hL₀_d (deriv φ s, φ s)) (hφ1 s) (hφ0 s)).deriv]; ring
  have hd_prod1 : DifferentiableAt ℝ (fun s ↦ deriv (deriv φ) s * L₀_v (deriv φ s, φ s)) t :=
    (hφ2 t).mul ((hL₀_v_d (deriv φ t, φ t)).comp (g := L₀_v) t ((hφ1 t).prodMk (hφ0 t)))
  have hd_prod2 : DifferentiableAt ℝ (fun s ↦ L₂_v (deriv φ s, φ s)) t :=
    (hL₂_v_d (deriv φ t, φ t)).comp (g := L₂_v) t ((hφ1 t).prodMk (hφ0 t))
  have hd_prod3 : DifferentiableAt ℝ (fun s ↦ deriv φ s * L₀_q (deriv φ s, φ s)) t :=
    (hφ1 t).mul ((hL₀_q_d (deriv φ t, φ t)).comp (g := L₀_q) t ((hφ1 t).prodMk (hφ0 t)))
  have hd_L1q : DifferentiableAt ℝ (fun s ↦ L₁_q (deriv φ s, φ s)) t :=
    (hL₁_q_d (deriv φ t, φ t)).comp (g := L₁_q) t ((hφ1 t).prodMk (hφ0 t))
  have hLred_q : deriv (fun s ↦ L₂ (deriv φ t, s) - deriv φ t * L₁_q (deriv φ t, s)) (φ t) =
      L₂_q (deriv φ t, φ t) - deriv φ t * deriv (fun s ↦ L₁_q (deriv φ t, s)) (φ t) :=
    ((diffAt_snd_slice hL₂_d (deriv φ t) (φ t)).hasDerivAt.sub
      ((diffAt_snd_slice hL₁_q_d (deriv φ t) (φ t)).hasDerivAt.const_mul (deriv φ t))).deriv
  have hLred_v_fn : (fun s ↦ deriv (fun u ↦ L₂ (u, φ s) - u * L₁_q (u, φ s)) (deriv φ s)) =
      fun s ↦ L₂_v (deriv φ s, φ s) - L₁_q (deriv φ s, φ s) -
        deriv φ s * L₀_q (deriv φ s, φ s) := funext fun s ↦ by
    have hmul : HasDerivAt (fun u ↦ u * L₁_q (u, φ s))
        (1 * L₁_q (deriv φ s, φ s) + deriv φ s * deriv (fun u ↦ L₁_q (u, φ s)) (deriv φ s))
        (deriv φ s) :=
      (hasDerivAt_id (deriv φ s)).mul (diffAt_fst_slice hL₁_q_d (deriv φ s) (φ s)).hasDerivAt
    have hd_s := deriv_fun_sub (diffAt_fst_slice hL₂_d (deriv φ s) (φ s)) hmul.differentiableAt
    change deriv (fun u ↦ L₂ (u, φ s) - u * L₁_q (u, φ s)) (deriv φ s) = _
    rw [hd_s, hmul.deriv, hmixed (deriv φ s) (φ s)]; ring
  have hL1q_deriv : deriv (fun s ↦ L₁_q (deriv φ s, φ s)) t =
      deriv (deriv φ) t * L₀_q (deriv φ t, φ t) +
        deriv φ t * deriv (fun s ↦ L₁_q (deriv φ t, s)) (φ t) := by
    rw [(hasDerivAt_comp_pair_real (hL₁_q_d (deriv φ t, φ t)) (hφ1 t) (hφ0 t)).deriv,
      hmixed (deriv φ t) (φ t)]; ring
  have hd_sub1 : deriv (fun s ↦ (L₂_v (deriv φ s, φ s) - L₁_q (deriv φ s, φ s)) -
      deriv φ s * L₀_q (deriv φ s, φ s)) t =
      deriv (fun s ↦ L₂_v (deriv φ s, φ s) - L₁_q (deriv φ s, φ s)) t -
        deriv (fun s ↦ deriv φ s * L₀_q (deriv φ s, φ s)) t :=
    deriv_fun_sub (hd_prod2.sub hd_L1q) hd_prod3
  have hd_sub2 : deriv (fun s ↦ L₂_v (deriv φ s, φ s) - L₁_q (deriv φ s, φ s)) t =
      deriv (fun s ↦ L₂_v (deriv φ s, φ s)) t - deriv (fun s ↦ L₁_q (deriv φ s, φ s)) t :=
    deriv_fun_sub hd_prod2 hd_L1q
  rw [secondOrderScalarEL_apply, firstOrderScalarEL_apply, hEL2_q, hEL2_v_fn, hEL2_a_fn,
    hL₀_deriv_fn, deriv_fun_add hd_prod1 hd_prod2, deriv_fun_add hd_prod1 hd_prod3, hLred_q,
    hLred_v_fn, hd_sub1, hd_sub2, hL1q_deriv]; ring

end AffineReduction

/-! ### $2 \times 2$ Schur-complement constancy theorem -/

section SchurReduction

/-- Case split for a degenerate symmetric $2 \times 2$ real matrix: if $K^{\top} = K$ and
$\det K = 0$, then either $K = 0$, $K_{11} \neq 0$, or $K_{00} \neq 0$. -/
theorem isSymm_fin_two_det_zero_cases {K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K.IsSymm) (hdet : K.det = 0) : K = 0 ∨ K 1 1 ≠ 0 ∨ K 0 0 ≠ 0 := by
  by_cases h11 : K 1 1 ≠ 0
  · exact Or.inr (Or.inl h11)
  · by_cases h00 : K 0 0 ≠ 0
    · exact Or.inr (Or.inr h00)
    · push Not at h11 h00; left
      rw [Matrix.det_fin_two, h00, h11, zero_mul, zero_sub, neg_eq_zero] at hdet
      have hsym : K 1 0 = K 0 1 := congrFun (congrFun hK.eq 0) 1
      rw [hsym] at hdet
      have h01 : K 0 1 = 0 := mul_self_eq_zero.mp hdet
      ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h01, hsym.trans h01, h11]

/-- $2 \times 2$ Schur-complement constancy theorem:
if $p_1, p_2 \colon \mathbb{R}^2 \to \mathbb{R}$ are differentiable at $(u, w(u))$ with singular
Jacobian $(\partial_u p_1)(\partial_w p_2) - (\partial_w p_1)(\partial_u p_2) = 0$ and
$\partial_w p_2(u, w(u)) \neq 0$, and $p_2(x, w(x)) = c$ near $u$ for a function $w$ differentiable
at $u$, then $x \mapsto p_1(x, w(x))$ has vanishing derivative at $u$. -/
theorem schur_complement_const_of_det_zero {p₁ p₂ : ℝ × ℝ → ℝ} {w : ℝ → ℝ} {u c : ℝ}
    (hp₁ : DifferentiableAt ℝ p₁ (u, w u)) (hp₂ : DifferentiableAt ℝ p₂ (u, w u))
    (hdet : deriv (fun x ↦ p₁ (x, w u)) u * deriv (fun y ↦ p₂ (u, y)) (w u) -
      deriv (fun y ↦ p₁ (u, y)) (w u) * deriv (fun x ↦ p₂ (x, w u)) u = 0)
    (hne : deriv (fun y ↦ p₂ (u, y)) (w u) ≠ 0) (hw : DifferentiableAt ℝ w u)
    (hc : ∀ᶠ x in 𝓝 u, p₂ (x, w x) = c) : HasDerivAt (fun x ↦ p₁ (x, w x)) 0 u := by
  have hd1 := hasDerivAt_comp_pair_real hp₁ differentiableAt_id hw
  have hd2 := hasDerivAt_comp_pair_real hp₂ differentiableAt_id hw
  have h2_eq := hd2.unique ((hasDerivAt_const u c).congr_of_eventuallyEq hc)
  simp only [id_eq, deriv_id, mul_one] at hd1 h2_eq
  have hprod : deriv (fun y ↦ p₂ (u, y)) (w u) *
      (deriv (fun x ↦ p₁ (x, w u)) u + deriv (fun y ↦ p₁ (u, y)) (w u) * deriv w u) = 0 := by
    calc deriv (fun y ↦ p₂ (u, y)) (w u) *
          (deriv (fun x ↦ p₁ (x, w u)) u + deriv (fun y ↦ p₁ (u, y)) (w u) * deriv w u)
        = (deriv (fun x ↦ p₁ (x, w u)) u * deriv (fun y ↦ p₂ (u, y)) (w u) -
            deriv (fun y ↦ p₁ (u, y)) (w u) * deriv (fun x ↦ p₂ (x, w u)) u) +
          deriv (fun y ↦ p₁ (u, y)) (w u) *
            (deriv (fun x ↦ p₂ (x, w u)) u + deriv (fun y ↦ p₂ (u, y)) (w u) * deriv w u) := by ring
      _ = 0 := by rw [hdet, h2_eq, mul_zero, add_zero]
  rwa [(mul_eq_zero.mp hprod).resolve_left hne] at hd1

/-- Combined Schur-complement constancy of the partial Legendre transform
$p_1(x, w(x))\,x + c\,w(x) - L(x, w(x))$ for a degenerate $2 \times 2$ Lagrangian `L`. -/
theorem hasDerivAt_partialLegendre_eq_zero_of_det_zero {L : ℝ × ℝ → ℝ} {w : ℝ → ℝ} {u c : ℝ}
    (hL : DifferentiableAt ℝ L (u, w u))
    (hp₁ : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ deriv (fun x ↦ L (x, z.2)) z.1) (u, w u))
    (hp₂ : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ deriv (fun y ↦ L (z.1, y)) z.2) (u, w u)) (hdet :
      deriv (fun x ↦ deriv (fun x' ↦ L (x', w u)) x) u *
        deriv (fun y ↦ deriv (fun y' ↦ L (u, y')) y) (w u) -
      deriv (fun y ↦ deriv (fun x' ↦ L (x', y)) u) (w u) *
        deriv (fun x ↦ deriv (fun y' ↦ L (x, y')) (w u)) u = 0)
    (hne : deriv (fun y ↦ deriv (fun y' ↦ L (u, y')) y) (w u) ≠ 0) (hw : DifferentiableAt ℝ w u)
    (hc : ∀ᶠ x in 𝓝 u, deriv (fun y ↦ L (x, y)) (w x) = c) :
    HasDerivAt (fun x ↦ deriv (fun x' ↦ L (x', w x)) x * x + c * w x - L (x, w x)) 0 u := by
  have hp₁_const := schur_complement_const_of_det_zero hp₁ hp₂ hdet hne hw hc
  let P₁ : ℝ → ℝ := fun x ↦ deriv (fun x' ↦ L (x', w x)) x
  have h1 : HasDerivAt (fun x ↦ P₁ x * x) (0 * u + P₁ u * 1) u := hp₁_const.mul (hasDerivAt_id u)
  have h2 : HasDerivAt (fun x ↦ c * w x) (c * deriv w u) u := hw.hasDerivAt.const_mul c
  have h3 := hasDerivAt_comp_pair_real hL differentiableAt_id hw
  simp only [id_eq, deriv_id, mul_one, hc.self_of_nhds] at h3
  convert (h1.add h2).sub h3 using 1; dsimp only [P₁]; ring

end SchurReduction

/-! ### Concrete benchmark witnesses -/

section Benchmarks

/-- Benchmark degenerate coupled Lagrangian $L(q, v) = \frac{1}{2}(v_0 + v_1)^2$ on
`(Fin 2 → ℝ) × (Fin 2 → ℝ)`. -/
noncomputable def degenerateCoupledLagrangian (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (z.2 0 + z.2 1) ^ 2

private lemma coordVelPartial_degenerateCoupledLagrangian (i : Fin 2)
    (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    coordVelPartial i degenerateCoupledLagrangian z = z.2 0 + z.2 1 := by
  rw [coordVelPartial_apply]
  fin_cases i
  · change deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * (s + z.2 1) ^ 2) (z.2 0) = z.2 0 + z.2 1
    rw [show (fun s : ℝ ↦ (1 / 2 : ℝ) * (s + z.2 1) ^ 2) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * ((s + z.2 1) * (s + z.2 1)) from funext fun s ↦ by ring]
    have hlin : HasDerivAt (fun s : ℝ ↦ s + z.2 1) (1 + 0) (z.2 0) :=
      (hasDerivAt_id (z.2 0)).fun_add (hasDerivAt_const (z.2 0) (z.2 1))
    rw [((hlin.fun_mul hlin).const_mul (1 / 2)).deriv]; ring
  · change deriv (fun s : ℝ ↦ (1 / 2 : ℝ) * (z.2 0 + s) ^ 2) (z.2 1) = z.2 0 + z.2 1
    rw [show (fun s : ℝ ↦ (1 / 2 : ℝ) * (z.2 0 + s) ^ 2) =
        fun s : ℝ ↦ (1 / 2 : ℝ) * ((z.2 0 + s) * (z.2 0 + s)) from funext fun s ↦ by ring]
    have hlin : HasDerivAt (fun s : ℝ ↦ z.2 0 + s) (0 + 1) (z.2 1) :=
      (hasDerivAt_const (z.2 1) (z.2 0)).fun_add (hasDerivAt_id (z.2 1))
    rw [((hlin.fun_mul hlin).const_mul (1 / 2)).deriv]; ring

/-- The kinetic matrix of `degenerateCoupledLagrangian` is identically
$\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$. -/
theorem kineticMatrix_degenerateCoupledLagrangian (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) (i j : Fin 2) :
    kineticMatrix degenerateCoupledLagrangian z i j = 1 := by
  rw [kineticMatrix_apply,
    show coordVelPartial i degenerateCoupledLagrangian = fun w ↦ w.2 0 + w.2 1 from
      funext (coordVelPartial_degenerateCoupledLagrangian i),
    coordVelPartial_add j (differentiableAt_pi.mp differentiableAt_snd 0)
      (differentiableAt_pi.mp differentiableAt_snd 1),
    coordVelPartial_coordVel, coordVelPartial_coordVel]
  fin_cases j <;> simp

/-- `degenerateCoupledLagrangian` has a degenerate kinetic matrix ($\det K = 0$) with nonzero null
vector `![1, -1]` and non-vanishing diagonal entries. -/
theorem det_kineticMatrix_degenerateCoupledLagrangian_eq_zero (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (kineticMatrix degenerateCoupledLagrangian z).det = 0 := by
  rw [Matrix.det_fin_two, kineticMatrix_degenerateCoupledLagrangian,
    kineticMatrix_degenerateCoupledLagrangian, kineticMatrix_degenerateCoupledLagrangian,
    kineticMatrix_degenerateCoupledLagrangian]; ring

/-- The vector `![1, -1]` lies in the kernel of `kineticMatrix degenerateCoupledLagrangian z`. -/
theorem kineticMatrix_degenerateCoupledLagrangian_mulVec_null (z : (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (kineticMatrix degenerateCoupledLagrangian z).mulVec ![1, -1] = 0 := by
  ext i; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.zero_apply]
  rw [kineticMatrix_degenerateCoupledLagrangian, kineticMatrix_degenerateCoupledLagrangian]
  norm_num

end Benchmarks

end Dynamics
