module

public import PaperLib.Dynamics.Hamiltonian.ComplexHamiltonianDeriv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Complex-Step Numerical Differentiation

This module develops the mathematical foundations of complex-step numerical differentiation
(Squire--Trapp, Martins--Sturdza--Alonso) for scalar and multivariate holomorphic functions
that take real values along the real axis.

## Main declarations

- Scalar reality predicate and closure: `NumericalAnalysis.IsRealOnRealScalar`,
  `NumericalAnalysis.isRealOnRealScalar_def`, `NumericalAnalysis.isRealOnRealScalar_iff`,
  algebraic closure (`const`, `zero`, `one`, `id`, `neg`, `add`, `sub`, `mul`, `pow`, `inv`,
  `div`, `comp`), analytic/polynomial closure (`Complex.exp`, `Complex.sin`, `Complex.cos`,
  `Complex.sinh`, `Complex.cosh`, `Complex.tanh`, and real `Polynomial.eval`), and links to
  `Dynamics.IsRealOnReal` (`NumericalAnalysis.isRealOnRealScalar_iff_isRealOnReal`,
  `NumericalAnalysis.isRealOnReal_comp_apply`, `NumericalAnalysis.isRealOnRealScalar_update`).
- Scalar complex-step operator and polynomial exactness: `NumericalAnalysis.complexStepDiff`,
  `NumericalAnalysis.complexStepDiff_def`, `NumericalAnalysis.complexStepDiff_apply`,
  linearity and product rules (`complexStepDiff_const`, `complexStepDiff_id`,
  `complexStepDiff_neg`, `complexStepDiff_add`, `complexStepDiff_sub`,
  `complexStepDiff_const_mul`, `complexStepDiff_mul`), exact zero-truncation-error identity on
  quadratic polynomials (`NumericalAnalysis.complexStepDiff_quadratic_eq`), cubic error identity
  (`NumericalAnalysis.complexStepDiff_cubic_eq`), and general odd-derivative alternating series for
  real polynomials (`NumericalAnalysis.complexStepDiff_polynomial_eval_sum_range`,
  `NumericalAnalysis.complexStepDiff_polynomial_eval_of_natDegree_le_two`).
- Reality of higher derivatives on the real axis:
  `NumericalAnalysis.im_hasDerivAt_ofReal_eq_zero`, `NumericalAnalysis.im_deriv_ofReal_eq_zero`,
  `NumericalAnalysis.im_iteratedDeriv_ofReal_eq_zero`, and
  `NumericalAnalysis.im_iteratedDeriv_ofReal_eq_zero_of_analyticAt`.
- Convergence and second-order $O(h^2)$ Taylor remainder bounds:
  `NumericalAnalysis.tendsto_complexStepDiff_nhdsNE`,
  `NumericalAnalysis.tendsto_complexStepDiff_nhdsNE_of_differentiableAt`,
  `NumericalAnalysis.complexStepDiff_sub_eq_integral`,
  `NumericalAnalysis.abs_complexStepDiff_sub_le`,
  `NumericalAnalysis.complexStepDiff_sub_isBigO`, and
  `NumericalAnalysis.complexStepDiff_sub_isBigO_on_ball`.
- Multivariate partial derivatives, gradients, and Jacobians:
  `NumericalAnalysis.complexStepPartial`, `NumericalAnalysis.complexStepGrad`,
  `NumericalAnalysis.complexStepJac`, their convergence limits
  (`NumericalAnalysis.tendsto_complexStepPartial_nhdsNE`,
  `NumericalAnalysis.tendsto_complexStepGrad_nhdsNE`,
  `NumericalAnalysis.tendsto_complexStepJac_nhdsNE`), and $O(h^2)$ entrywise and norm error bounds
  (`NumericalAnalysis.abs_complexStepPartial_sub_le`,
  `NumericalAnalysis.complexStepPartial_sub_isBigO`,
  `NumericalAnalysis.abs_complexStepGrad_sub_le`,
  `NumericalAnalysis.norm_complexStepGrad_sub_le`,
  `NumericalAnalysis.complexStepGrad_sub_isBigO`,
  `NumericalAnalysis.abs_complexStepJac_sub_le`,
  `NumericalAnalysis.complexStepJac_entry_sub_isBigO`,
  `NumericalAnalysis.norm_complexStepJac_sub_le`,
  `NumericalAnalysis.complexStepJac_sub_isBigO`).
- Frozen-parameter (`boxed-control`) complex-step chain rule:
  `NumericalAnalysis.complexStepPartial_frozen_param`,
  `NumericalAnalysis.abs_complexStepPartial_frozen_param_sub_le`,
  `NumericalAnalysis.tendsto_complexStepPartial_frozen_param_nhdsNE`,
  `NumericalAnalysis.complexStepPartial_frozen_param_of_joint_contDiffAt`,
  `NumericalAnalysis.complexStepPartial_frozen_param_gradTheta`, and
  `NumericalAnalysis.complexStepPartial_frozen_param_stationary`.
- Non-holomorphic and piecewise switching sharpness counterexamples:
  `NumericalAnalysis.exists_not_differentiable_complexStepDiff_ne_deriv` and
  `NumericalAnalysis.exists_piecewise_switching_unboxed_ne_frozen`.

## References

* Ehsan Taheri, John L. Junkins, Ilya Kolmanovsky, Anouck Girard, *A Novel Approach for Optimal
  Trajectory Design with Multiple Operation Modes of Propulsion System, Part 1*,
  arXiv:1910.09109 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

namespace NumericalAnalysis

open Asymptotics Filter Finset Matrix Polynomial
open scoped Matrix.Norms.Operator Topology

/-! ### Scalar Reality Predicate and Algebraic / Analytic Closure -/

section RealityClosure

/-- A scalar complex function `f : ℂ → ℂ` is real-valued on the real axis if `(f x).im = 0`
for every `x : ℝ`. -/
def IsRealOnRealScalar (f : ℂ → ℂ) : Prop := ∀ x : ℝ, (f x).im = 0

/-- Definitional equation for `NumericalAnalysis.IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_def (f : ℂ → ℂ) :
    IsRealOnRealScalar f = (∀ x : ℝ, (f x).im = 0) := rfl

/-- Characterization of `NumericalAnalysis.IsRealOnRealScalar`. -/
@[simp, grind =]
theorem isRealOnRealScalar_iff {f : ℂ → ℂ} :
    IsRealOnRealScalar f ↔ ∀ x : ℝ, (f x).im = 0 := Iff.rfl

/-- A function satisfying `IsRealOnRealScalar` agrees on `ℝ` with the coercion of its real
part. -/
theorem isRealOnRealScalar_eq_ofReal {f : ℂ → ℂ} (hf : IsRealOnRealScalar f) (x : ℝ) :
    f x = ((f x).re : ℂ) := Complex.ext rfl (by simp [hf x])

/-- Every real constant function satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_const (c : ℝ) : IsRealOnRealScalar (fun _ : ℂ ↦ (c : ℂ)) :=
  fun _ ↦ Complex.ofReal_im c

/-- The zero function satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_zero : IsRealOnRealScalar (0 : ℂ → ℂ) := fun _ ↦ Complex.zero_im

/-- The constant function `1` satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_one : IsRealOnRealScalar (1 : ℂ → ℂ) := fun _ ↦ Complex.one_im

/-- The identity function `id : ℂ → ℂ` satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_id : IsRealOnRealScalar id := fun x ↦ Complex.ofReal_im x

/-- The lambda identity `fun z : ℂ ↦ z` satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_fun_id : IsRealOnRealScalar (fun z : ℂ ↦ z) :=
  fun x ↦ Complex.ofReal_im x

/-- Negation preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.neg {f : ℂ → ℂ} (hf : IsRealOnRealScalar f) :
    IsRealOnRealScalar (-f) := fun x ↦ by simp [hf x]

/-- Pointwise negation preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.fun_neg {f : ℂ → ℂ} (hf : IsRealOnRealScalar f) :
    IsRealOnRealScalar (fun z ↦ -f z) := hf.neg

/-- Addition preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.add {f g : ℂ → ℂ} (hf : IsRealOnRealScalar f)
    (hg : IsRealOnRealScalar g) : IsRealOnRealScalar (f + g) := fun x ↦ by simp [hf x, hg x]

/-- Pointwise addition preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.fun_add {f g : ℂ → ℂ} (hf : IsRealOnRealScalar f)
    (hg : IsRealOnRealScalar g) : IsRealOnRealScalar (fun z ↦ f z + g z) := hf.add hg

/-- Subtraction preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.sub {f g : ℂ → ℂ} (hf : IsRealOnRealScalar f)
    (hg : IsRealOnRealScalar g) : IsRealOnRealScalar (f - g) := fun x ↦ by simp [hf x, hg x]

/-- Pointwise subtraction preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.fun_sub {f g : ℂ → ℂ} (hf : IsRealOnRealScalar f)
    (hg : IsRealOnRealScalar g) : IsRealOnRealScalar (fun z ↦ f z - g z) := hf.sub hg

/-- Multiplication preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.mul {f g : ℂ → ℂ} (hf : IsRealOnRealScalar f)
    (hg : IsRealOnRealScalar g) : IsRealOnRealScalar (f * g) :=
  fun x ↦ by simp [Complex.mul_im, hf x, hg x]

/-- Pointwise multiplication preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.fun_mul {f g : ℂ → ℂ} (hf : IsRealOnRealScalar f)
    (hg : IsRealOnRealScalar g) : IsRealOnRealScalar (fun z ↦ f z * g z) := hf.mul hg

/-- Natural-number powers preserve `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.pow {f : ℂ → ℂ} (hf : IsRealOnRealScalar f) (n : ℕ) :
    IsRealOnRealScalar (fun z ↦ f z ^ n) := by
  induction n with | zero => intro x; simp | succ k ih => simpa [pow_succ] using ih.fun_mul hf

/-- Multiplicative inversion (including totalized `0⁻¹ = 0`) preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.inv {f : ℂ → ℂ} (hf : IsRealOnRealScalar f) :
    IsRealOnRealScalar (fun z ↦ (f z)⁻¹) := fun x ↦ by
  dsimp only; rw [isRealOnRealScalar_eq_ofReal hf x, ← Complex.ofReal_inv, Complex.ofReal_im]

/-- Division preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.div {f g : ℂ → ℂ} (hf : IsRealOnRealScalar f)
    (hg : IsRealOnRealScalar g) : IsRealOnRealScalar (fun z ↦ f z / g z) := by
  simpa [div_eq_mul_inv] using hf.fun_mul hg.inv

/-- Composition preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.comp {f g : ℂ → ℂ} (hf : IsRealOnRealScalar f)
    (hg : IsRealOnRealScalar g) : IsRealOnRealScalar (f ∘ g) := fun x ↦ by
  simp only [Function.comp_apply]; rw [isRealOnRealScalar_eq_ofReal hg x]; exact hf (g x).re

/-- Pointwise composition preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.fun_comp {f g : ℂ → ℂ} (hf : IsRealOnRealScalar f)
    (hg : IsRealOnRealScalar g) : IsRealOnRealScalar (fun z ↦ f (g z)) := hf.comp hg

/-- `Complex.exp` satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_exp : IsRealOnRealScalar Complex.exp :=
  fun x ↦ by rw [← Complex.ofReal_exp, Complex.ofReal_im]

/-- Post-composition with `Complex.exp` preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.exp {f : ℂ → ℂ} (hf : IsRealOnRealScalar f) :
    IsRealOnRealScalar (fun z ↦ Complex.exp (f z)) := isRealOnRealScalar_exp.fun_comp hf

/-- `Complex.sin` satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_sin : IsRealOnRealScalar Complex.sin :=
  fun x ↦ by rw [← Complex.ofReal_sin, Complex.ofReal_im]

/-- Post-composition with `Complex.sin` preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.sin {f : ℂ → ℂ} (hf : IsRealOnRealScalar f) :
    IsRealOnRealScalar (fun z ↦ Complex.sin (f z)) := isRealOnRealScalar_sin.fun_comp hf

/-- `Complex.cos` satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_cos : IsRealOnRealScalar Complex.cos :=
  fun x ↦ by rw [← Complex.ofReal_cos, Complex.ofReal_im]

/-- Post-composition with `Complex.cos` preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.cos {f : ℂ → ℂ} (hf : IsRealOnRealScalar f) :
    IsRealOnRealScalar (fun z ↦ Complex.cos (f z)) := isRealOnRealScalar_cos.fun_comp hf

/-- `Complex.sinh` satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_sinh : IsRealOnRealScalar Complex.sinh := fun x ↦ by
  rw [Complex.sinh]
  exact ((isRealOnRealScalar_exp.fun_sub
    (isRealOnRealScalar_exp.fun_comp isRealOnRealScalar_fun_id.fun_neg)).div
    (isRealOnRealScalar_const 2)) x

/-- `Complex.cosh` satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_cosh : IsRealOnRealScalar Complex.cosh := fun x ↦ by
  rw [Complex.cosh]
  exact ((isRealOnRealScalar_exp.fun_add
    (isRealOnRealScalar_exp.fun_comp isRealOnRealScalar_fun_id.fun_neg)).div
    (isRealOnRealScalar_const 2)) x

/-- `Complex.tanh` satisfies `IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_tanh : IsRealOnRealScalar Complex.tanh := fun x ↦ by
  rw [Complex.tanh_eq_sinh_div_cosh]; exact (isRealOnRealScalar_sinh.div isRealOnRealScalar_cosh) x

/-- Post-composition with `Complex.tanh` preserves `IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.tanh {f : ℂ → ℂ} (hf : IsRealOnRealScalar f) :
    IsRealOnRealScalar (fun z ↦ Complex.tanh (f z)) := isRealOnRealScalar_tanh.fun_comp hf

/-- Evaluation of any real polynomial `p : Polynomial ℝ` mapped to `ℂ` satisfies
`IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_polynomial_eval (p : Polynomial ℝ) :
    IsRealOnRealScalar (fun z : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval z) := fun x ↦ by
  dsimp only; rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Complex.im_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  change (((p.coeff k : ℝ) : ℂ) * (x : ℂ) ^ k).im = 0
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Composing a real polynomial with an `IsRealOnRealScalar` function preserves
`IsRealOnRealScalar`. -/
theorem IsRealOnRealScalar.polynomial_eval (p : Polynomial ℝ) {f : ℂ → ℂ}
    (hf : IsRealOnRealScalar f) :
    IsRealOnRealScalar (fun z ↦ (p.map (algebraMap ℝ ℂ)).eval (f z)) :=
  (isRealOnRealScalar_polynomial_eval p).fun_comp hf

/-- Equivalence between `NumericalAnalysis.IsRealOnRealScalar` and `Dynamics.IsRealOnReal` on
one-variable `Unit → ℂ` vectors. -/
theorem isRealOnRealScalar_iff_isRealOnReal {f : ℂ → ℂ} :
    IsRealOnRealScalar f ↔ Dynamics.IsRealOnReal (fun z : Unit → ℂ ↦ f (z ())) :=
  ⟨fun hf x ↦ hf (x ()), fun hf x ↦ by simpa using hf (fun _ ↦ x)⟩

/-- Composing an `IsRealOnRealScalar` function with coordinate projection satisfies
`Dynamics.IsRealOnReal`. -/
theorem isRealOnReal_comp_apply {ι : Type*} {f : ℂ → ℂ} (hf : IsRealOnRealScalar f) (i : ι) :
    Dynamics.IsRealOnReal (fun z : ι → ℂ ↦ f (z i)) := fun x ↦ hf (x i)

/-- Every one-dimensional coordinate slice of a `Dynamics.IsRealOnReal` function satisfies
`NumericalAnalysis.IsRealOnRealScalar`. -/
theorem isRealOnRealScalar_update {ι : Type*} [DecidableEq ι] {g : (ι → ℂ) → ℂ}
    (hg : Dynamics.IsRealOnReal g) (x : ι → ℝ) (i : ι) :
    IsRealOnRealScalar (fun w : ℂ ↦ g (Function.update (Dynamics.ofRealVec x) i w)) := fun t ↦ by
  dsimp only
  have hvec : Function.update (Dynamics.ofRealVec x) i (t : ℂ) =
      Dynamics.ofRealVec (Function.update x i t) := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [hvec]; exact hg (Function.update x i t)

end RealityClosure

/-! ### Scalar Complex-Step Operator, Linearity, and Polynomial Exactness -/

section ScalarOperator

/-- The complex-step finite-difference approximation `Im(f(x + i h)) / h` to `f'(x)` for
`f : ℂ → ℂ` at `x : ℝ` with step size `h : ℝ`. -/
noncomputable def complexStepDiff (f : ℂ → ℂ) (x h : ℝ) : ℝ :=
  (f (x + h * Complex.I)).im / h

/-- Definitional equation for `NumericalAnalysis.complexStepDiff`. -/
theorem complexStepDiff_def (f : ℂ → ℂ) (x h : ℝ) :
    complexStepDiff f x h = (f (x + h * Complex.I)).im / h := rfl

/-- Evaluation formula for `NumericalAnalysis.complexStepDiff`. -/
@[simp, grind =]
theorem complexStepDiff_apply (f : ℂ → ℂ) (x h : ℝ) :
    complexStepDiff f x h = (f (x + h * Complex.I)).im / h := rfl

/-- Complex-step differentiation vanishes on real constants. -/
theorem complexStepDiff_const (c x h : ℝ) : complexStepDiff (fun _ : ℂ ↦ (c : ℂ)) x h = 0 := by
  simp

/-- Complex-step differentiation of `id : ℂ → ℂ` is exact (`= 1`) for all `h ≠ 0`. -/
theorem complexStepDiff_id {x h : ℝ} (hh : h ≠ 0) : complexStepDiff id x h = 1 := by
  simp [div_self hh]

/-- Complex-step differentiation of `fun z : ℂ ↦ z` is exact (`= 1`) for all `h ≠ 0`. -/
theorem complexStepDiff_fun_id {x h : ℝ} (hh : h ≠ 0) :
    complexStepDiff (fun z : ℂ ↦ z) x h = 1 := complexStepDiff_id hh

/-- Complex-step differentiation commutes with negation. -/
theorem complexStepDiff_neg (f : ℂ → ℂ) (x h : ℝ) :
    complexStepDiff (fun z ↦ -f z) x h = -complexStepDiff f x h := by simp [neg_div]

/-- Complex-step differentiation is additive. -/
theorem complexStepDiff_add (f g : ℂ → ℂ) (x h : ℝ) :
    complexStepDiff (fun z ↦ f z + g z) x h = complexStepDiff f x h + complexStepDiff g x h := by
  simp [add_div]

/-- Complex-step differentiation commutes with subtraction. -/
theorem complexStepDiff_sub (f g : ℂ → ℂ) (x h : ℝ) :
    complexStepDiff (fun z ↦ f z - g z) x h = complexStepDiff f x h - complexStepDiff g x h := by
  simp [sub_div]

/-- Complex-step differentiation commutes with real scalar multiplication. -/
theorem complexStepDiff_const_mul (c : ℝ) (f : ℂ → ℂ) (x h : ℝ) :
    complexStepDiff (fun z ↦ (c : ℂ) * f z) x h = c * complexStepDiff f x h := by
  simp [mul_div_assoc]

/-- Complex-step product rule for arbitrary complex functions. -/
theorem complexStepDiff_mul (f g : ℂ → ℂ) (x h : ℝ) :
    complexStepDiff (fun z ↦ f z * g z) x h =
      (f (x + h * Complex.I)).re * complexStepDiff g x h +
        complexStepDiff f x h * (g (x + h * Complex.I)).re := by
  simp only [complexStepDiff_apply, Complex.mul_im]; ring

/-- Exact zero-truncation-error identity on quadratic real polynomials:
`complexStepDiff (z ↦ a₀ + a₁ * z + a₂ * z ^ 2) x h = a₁ + 2 * a₂ * x` for all `h ≠ 0`. -/
theorem complexStepDiff_quadratic_eq (a₀ a₁ a₂ x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    complexStepDiff (fun z : ℂ ↦ (a₀ : ℂ) + (a₁ : ℂ) * z + (a₂ : ℂ) * z ^ 2) x h =
      a₁ + 2 * a₂ * x := by
  rw [complexStepDiff_apply]
  have him : ((a₀ : ℂ) + (a₁ : ℂ) * ((x : ℂ) + h * Complex.I) +
      (a₂ : ℂ) * ((x : ℂ) + h * Complex.I) ^ 2).im = (a₁ + 2 * a₂ * x) * h := by
    simp only [Complex.add_im, Complex.add_re, Complex.ofReal_im, Complex.ofReal_re,
      Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, sq]; ring
  rw [him, mul_div_cancel_right₀ _ hh]

/-- Exact cubic complex-step identity `complexStepDiff (z ↦ z ^ 3) x h = 3 * x ^ 2 - h ^ 2`
for all `h ≠ 0`, demonstrating the exact `-h ^ 2` truncation term. -/
theorem complexStepDiff_cubic_eq (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    complexStepDiff (fun z : ℂ ↦ z ^ 3) x h = 3 * x ^ 2 - h ^ 2 := by
  rw [complexStepDiff_apply]
  have him : (((x : ℂ) + h * Complex.I) ^ 3).im = (3 * x ^ 2 - h ^ 2) * h := by
    have hpow : ((x : ℂ) + h * Complex.I) ^ 3 =
        ((x : ℂ) + h * Complex.I) * ((x : ℂ) + h * Complex.I) * ((x : ℂ) + h * Complex.I) := by
      ring
    rw [hpow]; simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  rw [him, mul_div_cancel_right₀ _ hh]

private lemma im_ofReal_mul_I_pow_even (h : ℝ) (m : ℕ) :
    (((h : ℂ) * Complex.I) ^ (2 * m)).im = 0 := by
  have hpow : ((h : ℂ) * Complex.I) ^ (2 * m) = (((-1 : ℝ) ^ m * h ^ (2 * m) : ℝ) : ℂ) := by
    rw [pow_mul, mul_pow, Complex.I_sq]; push_cast; ring
  rw [hpow, Complex.ofReal_im]

private lemma im_ofReal_mul_I_pow_odd (h : ℝ) (m : ℕ) :
    (((h : ℂ) * Complex.I) ^ (2 * m + 1)).im = (-1 : ℝ) ^ m * h ^ (2 * m + 1) := by
  have hpow : ((h : ℂ) * Complex.I) ^ (2 * m + 1) =
      ((((-1 : ℝ) ^ m * h ^ (2 * m + 1) : ℝ) : ℂ) * Complex.I) := by
    rw [pow_succ, pow_mul, mul_pow, Complex.I_sq]; push_cast; ring
  rw [hpow, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring

/-- General real polynomial expansion for complex-step differentiation: for every
`p : Polynomial ℝ`, `x : ℝ`, and `h ≠ 0`,
`complexStepDiff (fun z ↦ (p.map (algebraMap ℝ ℂ)).eval z) x h` equals the alternating sum of
odd-order Taylor derivatives
`∑ m ∈ Finset.range ((p.natDegree + 1) / 2), (-1)^m * (p^[2m+1](x) / (2m+1)!) * h^(2m)`. -/
theorem complexStepDiff_polynomial_eval_sum_range (p : Polynomial ℝ) (x : ℝ)
    {h : ℝ} (hh : h ≠ 0) :
    complexStepDiff (fun z : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval z) x h =
      ∑ m ∈ Finset.range ((p.natDegree + 1) / 2),
        (-1 : ℝ) ^ m *
          ((Polynomial.derivative^[2 * m + 1] p).eval x /
            ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) *
          h ^ (2 * m) := by
  let q : Polynomial ℝ := Polynomial.taylor x p
  have heval : (p.map (algebraMap ℝ ℂ)).eval ((x : ℂ) + h * Complex.I) =
      ∑ k ∈ Finset.range (p.natDegree + 1),
        ((q.coeff k : ℝ) : ℂ) * ((h : ℂ) * Complex.I) ^ k := by
    have hshift : (p.map (algebraMap ℝ ℂ)).eval ((x : ℂ) + h * Complex.I) =
        (q.map (algebraMap ℝ ℂ)).eval (h * Complex.I) := by
      have hx : ((x : ℂ)) = algebraMap ℝ ℂ x := rfl
      rw [add_comm, hx, ← Polynomial.taylor_eval, Polynomial.map_taylor]
    rw [hshift, Polynomial.eval_eq_sum_range']
    · refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Polynomial.coeff_map]; rfl
    · simpa [q] using (Polynomial.natDegree_map_le (f := algebraMap ℝ ℂ) (p := q))
  have him : ((p.map (algebraMap ℝ ℂ)).eval ((x : ℂ) + h * Complex.I)).im =
      ∑ k ∈ Finset.range (p.natDegree + 1), q.coeff k * (((h : ℂ) * Complex.I) ^ k).im := by
    rw [heval, Complex.im_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hsplit : (∑ m ∈ Finset.range ((p.natDegree + 1) / 2),
        q.coeff (2 * m + 1) * ((-1 : ℝ) ^ m * h ^ (2 * m + 1))) =
      ∑ k ∈ Finset.range (p.natDegree + 1), q.coeff k * (((h : ℂ) * Complex.I) ^ k).im := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p.natDegree + 1)) Odd]
    have heven : ∑ k ∈ (Finset.range (p.natDegree + 1)).filter (fun k ↦ ¬ Odd k),
        q.coeff k * (((h : ℂ) * Complex.I) ^ k).im = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨m, rfl⟩ := Nat.not_odd_iff_even.mp (Finset.mem_filter.mp hk).2
      rw [← two_mul, im_ofReal_mul_I_pow_even, mul_zero]
    rw [heven, add_zero]
    refine Finset.sum_bij (fun m _ ↦ 2 * m + 1)
      (fun m hm ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hm; omega), ⟨m, rfl⟩⟩)
      (fun m₁ _ m₂ _ h12 ↦ by omega)
      (fun k hk ↦ by
        rcases Finset.mem_filter.mp hk with ⟨hk_range, ⟨m, rfl⟩⟩
        rw [Finset.mem_range] at hk_range; exact ⟨m, Finset.mem_range.mpr (by omega), rfl⟩)
      (fun m _ ↦ by rw [im_ofReal_mul_I_pow_odd])
  rw [complexStepDiff_apply, him, ← hsplit, Finset.sum_div]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hqcoeff : q.coeff (2 * m + 1) =
      (Polynomial.derivative^[2 * m + 1] p).eval x /
        ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) := by
    have hfac := congrArg (Polynomial.eval x)
      (congrFun (Polynomial.factorial_smul_hasseDeriv (2 * m + 1)) p)
    rw [LinearMap.smul_apply, nsmul_eq_mul, Polynomial.eval_mul, Polynomial.eval_natCast,
      mul_comm] at hfac
    rw [Polynomial.taylor_coeff]
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hfac
  rw [hqcoeff]
  have hpow_div : h ^ (2 * m + 1) / h = h ^ (2 * m) := by rw [pow_succ, mul_div_cancel_right₀ _ hh]
  calc
    (Polynomial.derivative^[2 * m + 1] p).eval x /
        ((Nat.factorial (2 * m + 1) : ℕ) : ℝ) * ((-1 : ℝ) ^ m * h ^ (2 * m + 1)) / h
      = (-1 : ℝ) ^ m * ((Polynomial.derivative^[2 * m + 1] p).eval x /
          ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) * (h ^ (2 * m + 1) / h) := by ring
    _ = (-1 : ℝ) ^ m * ((Polynomial.derivative^[2 * m + 1] p).eval x /
          ((Nat.factorial (2 * m + 1) : ℕ) : ℝ)) * h ^ (2 * m) := by rw [hpow_div]

/-- Every real polynomial of degree at most `2` is differentiated with zero truncation error by
`complexStepDiff` for every nonzero real step size `h`. -/
theorem complexStepDiff_polynomial_eval_of_natDegree_le_two (p : Polynomial ℝ)
    (hp : p.natDegree ≤ 2) (x : ℝ) {h : ℝ} (hh : h ≠ 0) :
    complexStepDiff (fun z : ℂ ↦ (p.map (algebraMap ℝ ℂ)).eval z) x h =
      p.derivative.eval x := by
  rw [complexStepDiff_polynomial_eval_sum_range p x hh]
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | hpos
  · have hdiv : (p.natDegree + 1) / 2 = 0 := by omega
    rw [hdiv, Finset.sum_range_zero, Polynomial.eq_C_of_natDegree_eq_zero h0,
      Polynomial.derivative_C, Polynomial.eval_zero]
  · have hdiv : (p.natDegree + 1) / 2 = 1 := by omega
    rw [hdiv, Finset.sum_range_one]; simp

end ScalarOperator

/-! ### Reality of Higher Derivatives Along the Real Axis -/

section HigherDerivReality

/-- If `f : ℂ → ℂ` satisfies `IsRealOnRealScalar f` and `HasDerivAt f f' (x : ℂ)`, then `f'.im = 0`.
-/
theorem im_hasDerivAt_ofReal_eq_zero {f : ℂ → ℂ} {f' : ℂ} {x : ℝ}
    (hreal : IsRealOnRealScalar f) (hf : HasDerivAt f f' (x : ℂ)) : f'.im = 0 := by
  have him : HasDerivAt (fun t : ℝ ↦ (f (t : ℂ)).im) f'.im x :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf.comp_ofReal
  have hzero : (fun t : ℝ ↦ (f (t : ℂ)).im) = fun _ ↦ (0 : ℝ) := funext hreal
  rw [hzero] at him; exact him.unique (hasDerivAt_const x (0 : ℝ))

/-- The complex derivative at any real point of a function satisfying `IsRealOnRealScalar` has
zero imaginary part. -/
theorem im_deriv_ofReal_eq_zero {f : ℂ → ℂ} (hreal : IsRealOnRealScalar f) (x : ℝ) :
    (deriv f (x : ℂ)).im = 0 := by
  by_cases hdiff : DifferentiableAt ℂ f (x : ℂ)
  · exact im_hasDerivAt_ofReal_eq_zero hreal hdiff.hasDerivAt
  · rw [deriv_zero_of_not_differentiableAt hdiff, Complex.zero_im]

private lemma contDiffOn_iteratedDeriv_of_isOpen {f : ℂ → ℂ} {U : Set ℂ} {n : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℂ n f U) :
    ∀ j ≤ n, ContDiffOn ℂ (n - j) (iteratedDeriv j f) U := by
  intro j; induction j with
  | zero => intro _; simpa using hf
  | succ j ih =>
    intro hj
    have hsub : ((n - (j + 1) : ℕ) : WithTop ℕ∞) + 1 ≤ ((n - j : ℕ) : WithTop ℕ∞) := by
      norm_cast; omega
    rw [iteratedDeriv_succ]; exact (ih (Nat.le_of_succ_le hj)).deriv_of_isOpen hU hsub

/-- If `f : ℂ → ℂ` satisfies `IsRealOnRealScalar f` and is `ContDiffAt ℂ n f (x : ℂ)`, then
`(iteratedDeriv k f (x : ℂ)).im = 0` for all `k ≤ n`. -/
theorem im_iteratedDeriv_ofReal_eq_zero {f : ℂ → ℂ} (hreal : IsRealOnRealScalar f)
    {x : ℝ} {n k : ℕ} (hf : ContDiffAt ℂ n f (x : ℂ)) (hk : k ≤ n) :
    (iteratedDeriv k f (x : ℂ)).im = 0 := by
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ ((n : ℕ) : WithTop ℕ∞) := by exact_mod_cast hk
  rcases hf.contDiffOn' hk' (by simp) with ⟨U, hU, hxU, hfU⟩
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hfU
  have hclaim : ∀ j ≤ k, ∀ y : ℝ, (y : ℂ) ∈ U → (iteratedDeriv j f (y : ℂ)).im = 0 := by
    intro j; induction j with
    | zero => intro _ y _; exact hreal y
    | succ j ih =>
      intro hj y hyU
      have hj_le : j ≤ k := Nat.le_of_succ_le hj
      have hk1 : (1 : WithTop ℕ∞) ≤ ((k - j : ℕ) : WithTop ℕ∞) := by norm_cast; omega
      have hdiff_on :=
        ((contDiffOn_iteratedDeriv_of_isOpen hU hfU j hj_le).of_le hk1).differentiableOn one_ne_zero
      have hdiff_at := (hdiff_on _ hyU).differentiableAt (hU.mem_nhds hyU)
      have him : HasDerivAt (fun t : ℝ ↦ (iteratedDeriv j f (t : ℂ)).im)
          (deriv (iteratedDeriv j f) (y : ℂ)).im y :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt y hdiff_at.hasDerivAt.comp_ofReal
      have hev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 y] fun t : ℝ ↦ (iteratedDeriv j f (t : ℂ)).im := by
        filter_upwards [(Complex.continuous_ofReal.isOpen_preimage U hU).mem_nhds hyU] with t ht
        exact (ih hj_le t ht).symm
      rw [iteratedDeriv_succ]
      exact (him.congr_of_eventuallyEq hev).unique (hasDerivAt_const y (0 : ℝ))
  exact hclaim k le_rfl x hxU

/-- If `f : ℂ → ℂ` satisfies `IsRealOnRealScalar f` and is complex analytic at `(x : ℂ)`, then
`(iteratedDeriv k f (x : ℂ)).im = 0` for every `k : ℕ`. -/
theorem im_iteratedDeriv_ofReal_eq_zero_of_analyticAt {f : ℂ → ℂ}
    (hreal : IsRealOnRealScalar f) {x : ℝ} (hf : AnalyticAt ℂ f (x : ℂ)) (k : ℕ) :
    (iteratedDeriv k f (x : ℂ)).im = 0 :=
  im_iteratedDeriv_ofReal_eq_zero hreal (hf.contDiffAt.of_le le_top) (le_refl k)

end HigherDerivReality

/-! ### First-Order Convergence and Second-Order Taylor Remainder Bounds -/

section ConvergenceAndError

private lemma re_sub_div_mul_I_eq_complexStepDiff {f : ℂ → ℂ}
    (hreal : IsRealOnRealScalar f) (x h : ℝ) :
    ((f ((x : ℂ) + h * Complex.I) - f (x : ℂ)) / ((h : ℂ) * Complex.I)).re =
      complexStepDiff f x h := by
  by_cases hh : h = 0
  · subst hh; simp
  have himx : (f (x : ℂ)).im = 0 := hreal x
  have hdiv : (f ((x : ℂ) + h * Complex.I) - f (x : ℂ)) / ((h : ℂ) * Complex.I) =
      (((f ((x : ℂ) + h * Complex.I)).im / h : ℝ) : ℂ) -
        ((((f ((x : ℂ) + h * Complex.I)).re - (f (x : ℂ)).re) / h : ℝ) : ℂ) * Complex.I := by
    rw [div_eq_iff (mul_ne_zero (Complex.ofReal_ne_zero.mpr hh) Complex.I_ne_zero)]
    apply Complex.ext <;> simp [himx] <;> field_simp
  rw [hdiv]; simp [complexStepDiff_apply]

/-- First-order convergence of `complexStepDiff f x` along the punctured neighborhood `𝓝[≠] 0`:
if `HasDerivAt f f' (x : ℂ)` and `IsRealOnRealScalar f`, then
`Filter.Tendsto (complexStepDiff f x) (𝓝[≠] 0) (𝓝 f'.re)`. -/
theorem tendsto_complexStepDiff_nhdsNE {f : ℂ → ℂ} {f' : ℂ} {x : ℝ}
    (hf : HasDerivAt f f' (x : ℂ)) (hreal : IsRealOnRealScalar f) :
    Filter.Tendsto (complexStepDiff f x) (𝓝[≠] (0 : ℝ)) (𝓝 f'.re) := by
  have hslope := hasDerivAt_iff_tendsto_slope.mp hf
  have hpath : Filter.Tendsto (fun h : ℝ ↦ (x : ℂ) + (h : ℂ) * Complex.I)
      (𝓝[≠] (0 : ℝ)) (𝓝[≠] (x : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun h : ℝ ↦ (x : ℂ) + (h : ℂ) * Complex.I) :=
        continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
      have h0 : Filter.Tendsto (fun h : ℝ ↦ (x : ℂ) + (h : ℂ) * Complex.I)
          (𝓝 (0 : ℝ)) (𝓝 (x : ℂ)) := by simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
      exact h0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hh ⊢
      intro heq
      have hmul0 : (h : ℂ) * Complex.I = 0 := by simpa using congrArg (fun z : ℂ ↦ z - (x : ℂ)) heq
      rcases mul_eq_zero.mp hmul0 with h0 | hI
      · exact hh (Complex.ofReal_eq_zero.mp h0)
      · exact Complex.I_ne_zero hI
  have hcomp : Filter.Tendsto
      (fun h : ℝ ↦ (f ((x : ℂ) + (h : ℂ) * Complex.I) - f (x : ℂ)) / ((h : ℂ) * Complex.I))
      (𝓝[≠] (0 : ℝ)) (𝓝 f') :=
    (hslope.comp hpath).congr fun h ↦ by
      simp only [Function.comp_apply, slope_def_field, add_sub_cancel_left]
  exact (Complex.continuous_re.continuousAt.tendsto.comp hcomp).congr
    fun h ↦ re_sub_div_mul_I_eq_complexStepDiff hreal x h

/-- First-order convergence of `complexStepDiff f x` along `𝓝[≠] 0` assuming
`DifferentiableAt ℂ f (x : ℂ)` and `IsRealOnRealScalar f`. -/
theorem tendsto_complexStepDiff_nhdsNE_of_differentiableAt {f : ℂ → ℂ} {x : ℝ}
    (hf : DifferentiableAt ℂ f (x : ℂ)) (hreal : IsRealOnRealScalar f) :
    Filter.Tendsto (complexStepDiff f x) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv f (x : ℂ)).re) :=
  tendsto_complexStepDiff_nhdsNE hf.hasDerivAt hreal

private lemma abs_le_of_mem_uIcc_zero {t h : ℝ} (ht : t ∈ Set.uIcc (0 : ℝ) h) : |t| ≤ |h| := by
  rcases Set.mem_uIcc.mp ht with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact abs_le.mpr ⟨(neg_nonpos.mpr (abs_nonneg h)).trans h0, h1.trans (le_abs_self h)⟩
  · exact abs_le.mpr ⟨(neg_le_of_neg_le (neg_le_abs h)).trans h0, h1.trans (abs_nonneg h)⟩

private lemma add_ofReal_mul_I_mem_ball {x R t : ℝ} (ht : |t| < R) :
    (x : ℂ) + (t : ℂ) * Complex.I ∈ Metric.ball (x : ℂ) R := by
  rw [Metric.mem_ball, dist_eq_norm]
  have hsub : (x : ℂ) + (t : ℂ) * Complex.I - (x : ℂ) = (t : ℂ) * Complex.I := by ring
  rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]; exact ht

private lemma contDiffAt_comp_add_mul_I {f : ℂ → ℂ} {x R t : ℝ} {n : ℕ}
    (hf : ContDiffOn ℂ n f (Metric.ball (x : ℂ) R)) (ht : |t| < R) :
    ContDiffAt ℝ n (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)) t := by
  have hz := add_ofReal_mul_I_mem_ball (x := x) ht
  have hf_at := (hf.contDiffAt (Metric.isOpen_ball.mem_nhds hz)).restrict_scalars ℝ
  have hpath : ContDiff ℝ n (fun s : ℝ ↦ (x : ℂ) + Complex.ofRealCLM s • Complex.I) :=
    contDiff_const.add (Complex.ofRealCLM.contDiff.smul contDiff_const)
  exact (hf_at.comp t hpath.contDiffAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ by simp)

private lemma contDiffOn_comp_add_mul_I_uIcc {f : ℂ → ℂ} {x R h : ℝ} {n : ℕ}
    (hf : ContDiffOn ℂ n f (Metric.ball (x : ℂ) R)) (hhR : |h| < R) :
    ContDiffOn ℝ n (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)) (Set.uIcc (0 : ℝ) h) :=
  fun _ ht ↦ (contDiffAt_comp_add_mul_I hf
    ((abs_le_of_mem_uIcc_zero ht).trans_lt hhR)).contDiffWithinAt

private lemma iteratedDeriv_comp_add_mul_I {f : ℂ → ℂ} {x R : ℝ} {n : ℕ}
    (hf : ContDiffOn ℂ n f (Metric.ball (x : ℂ) R)) :
    ∀ k ≤ n, ∀ t : ℝ, |t| < R →
      iteratedDeriv k (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)) t =
        Complex.I ^ k * iteratedDeriv k f ((x : ℂ) + (t : ℂ) * Complex.I) := by
  intro k
  induction k with
  | zero => intro _ t _; simp
  | succ k ih =>
    intro hk t ht
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hk1 : (1 : WithTop ℕ∞) ≤ ((n - k : ℕ) : WithTop ℕ∞) := by norm_cast; omega
    have hdiff_on : DifferentiableOn ℂ (iteratedDeriv k f) (Metric.ball (x : ℂ) R) :=
      ((contDiffOn_iteratedDeriv_of_isOpen Metric.isOpen_ball hf k hk_le).of_le
        hk1).differentiableOn one_ne_zero
    have hz := add_ofReal_mul_I_mem_ball (x := x) ht
    have hdiff_at := (hdiff_on _ hz).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    have hpath : HasDerivAt (fun s : ℝ ↦ (x : ℂ) + (s : ℂ) * Complex.I) Complex.I t := by
      have h1 :=
        (hasDerivAt_const t (x : ℂ)).add (Complex.ofRealCLM.hasDerivAt.smul_const Complex.I)
      convert h1 using 1 <;> [ext s; skip] <;> simp
    have hf_fderiv : HasFDerivAt (iteratedDeriv k f)
        ((ContinuousLinearMap.smulRight 1 (deriv (iteratedDeriv k f)
          ((x : ℂ) + (t : ℂ) * Complex.I)) : ℂ →L[ℂ] ℂ).restrictScalars ℝ)
        ((x : ℂ) + (t : ℂ) * Complex.I) :=
      hdiff_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hcomp_deriv : HasDerivAt
        (fun s : ℝ ↦ iteratedDeriv k f ((x : ℂ) + (s : ℂ) * Complex.I))
        (Complex.I * deriv (iteratedDeriv k f) ((x : ℂ) + (t : ℂ) * Complex.I)) t := by
      refine (hf_fderiv.comp_hasDerivAt t hpath).congr_deriv ?_; simp [mul_comm]
    have hmul_deriv : HasDerivAt
        (fun s : ℝ ↦ Complex.I ^ k * iteratedDeriv k f ((x : ℂ) + (s : ℂ) * Complex.I))
        (Complex.I ^ (k + 1) * iteratedDeriv (k + 1) f ((x : ℂ) + (t : ℂ) * Complex.I)) t := by
      convert hcomp_deriv.const_mul (Complex.I ^ k) using 1
      rw [iteratedDeriv_succ, pow_succ]; ring
    have hev : iteratedDeriv k (fun s : ℝ ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ Complex.I ^ k * iteratedDeriv k f ((x : ℂ) + (s : ℂ) * Complex.I) := by
      have hmem : Metric.ball (0 : ℝ) R ∈ 𝓝 t :=
        Metric.isOpen_ball.mem_nhds (by simpa [Real.dist_eq] using ht)
      filter_upwards [hmem] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs; exact ih hk_le s hs
    rw [iteratedDeriv_succ, hev.deriv_eq, hmul_deriv.deriv]

/-- Exact Taylor integral remainder identity for complex-step differentiation of a `C^3`
holomorphic function on `Metric.ball (x : ℂ) R` that is real on `ℝ`. -/
theorem complexStepDiff_sub_eq_integral {f : ℂ → ℂ} {x R : ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℂ 3 f (Metric.ball (x : ℂ) R))
    (hreal : IsRealOnRealScalar f) {h : ℝ} (hh0 : h ≠ 0) (hhR : |h| < R) :
    complexStepDiff f x h - (deriv f (x : ℂ)).re =
      (∫ t in (0 : ℝ)..h, ((h - t) ^ 2 / 2) •
        (Complex.I ^ 3 * iteratedDeriv 3 f ((x : ℂ) + (t : ℂ) * Complex.I))).im / h := by
  let g : ℝ → ℂ := fun s ↦ f ((x : ℂ) + (s : ℂ) * Complex.I)
  have htaylor := taylor_integral_remainder (f := g) (x₀ := (0 : ℝ)) (x := h) (n := 2)
    (contDiffOn_comp_add_mul_I_uIcc hf hhR)
  have hudiff : UniqueDiffOn ℝ (Set.uIcc (0 : ℝ) h) := uniqueDiffOn_uIcc hh0.symm
  have hg0_cd : ContDiffAt ℝ 3 g 0 := contDiffAt_comp_add_mul_I hf (by simpa using hR)
  have hpoly : taylorWithinEval g 2 (Set.uIcc (0 : ℝ) h) 0 h =
      f (x : ℂ) + ((h : ℂ) * Complex.I) * deriv f (x : ℂ) -
        (((h ^ 2 / 2 : ℝ) : ℂ) * iteratedDeriv 2 f (x : ℂ)) := by
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : iteratedDerivWithin 0 g (Set.uIcc (0 : ℝ) h) 0 = f (x : ℂ) := by simp [g]
    have h1 : iteratedDerivWithin 1 g (Set.uIcc (0 : ℝ) h) 0 = Complex.I * deriv f (x : ℂ) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hudiff (hg0_cd.of_le (by norm_num))
        Set.left_mem_uIcc, iteratedDeriv_comp_add_mul_I hf 1 (by norm_num) 0 (by simpa using hR)]
      simp
    have h2 : iteratedDerivWithin 2 g (Set.uIcc (0 : ℝ) h) 0 =
        Complex.I ^ 2 * iteratedDeriv 2 f (x : ℂ) := by
      rw [iteratedDerivWithin_eq_iteratedDeriv hudiff (hg0_cd.of_le (by norm_num))
        Set.left_mem_uIcc, iteratedDeriv_comp_add_mul_I hf 2 (by norm_num) 0 (by simpa using hR)]
      simp
    rw [h0, h1, h2]
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, sub_zero, pow_zero, mul_one, one_smul,
      Nat.factorial_one, pow_one, Nat.factorial_two, Nat.cast_ofNat]
    rw [Complex.real_smul, Complex.real_smul, Complex.I_sq]; push_cast; ring
  have hx_cd := hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have him2 : (iteratedDeriv 2 f (x : ℂ)).im = 0 :=
    im_iteratedDeriv_ofReal_eq_zero hreal hx_cd (by norm_num)
  have hpoly_im : (taylorWithinEval g 2 (Set.uIcc (0 : ℝ) h) 0 h).im =
      h * (deriv f (x : ℂ)).re := by
    rw [hpoly]; simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, hreal x, im_deriv_ofReal_eq_zero hreal x,
      him2]; ring
  have hint_congr : (∫ t in (0 : ℝ)..h, ((h - t) ^ 2 / ((Nat.factorial 2 : ℕ) : ℝ)) •
        iteratedDerivWithin (2 + 1) g (Set.uIcc (0 : ℝ) h) t) =
      ∫ t in (0 : ℝ)..h, ((h - t) ^ 2 / 2) •
        (Complex.I ^ 3 * iteratedDeriv 3 f ((x : ℂ) + (t : ℂ) * Complex.I)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    have ht_abs := abs_le_of_mem_uIcc_zero ht
    rw [iteratedDerivWithin_eq_iteratedDeriv hudiff
        (contDiffAt_comp_add_mul_I hf (ht_abs.trans_lt hhR)) ht,
      iteratedDeriv_comp_add_mul_I hf 3 le_rfl t (ht_abs.trans_lt hhR)]
    simp [Nat.factorial_two]
  have him_eq := congrArg Complex.im htaylor
  rw [Complex.sub_im, hpoly_im, hint_congr] at him_eq
  rw [complexStepDiff_apply, ← him_eq, sub_div, mul_div_cancel_left₀ _ hh0]

/-- Quantitative second-order Taylor remainder bound for complex-step differentiation: if `f` is
`ContDiffOn ℂ 3 f (Metric.ball (x : ℂ) R)` with `0 < R` and `IsRealOnRealScalar f`, and
`‖iteratedDeriv 3 f z‖ ≤ M` on `Metric.ball (x : ℂ) R`, then for all `h : ℝ` with `0 < |h|` and
`|h| < R`, `|complexStepDiff f x h - (deriv f (x : ℂ)).re| ≤ (M / 6) * h ^ 2`. -/
theorem abs_complexStepDiff_sub_le {f : ℂ → ℂ} {x R M : ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℂ 3 f (Metric.ball (x : ℂ) R))
    (hreal : IsRealOnRealScalar f)
    (hM : ∀ z ∈ Metric.ball (x : ℂ) R, ‖iteratedDeriv 3 f z‖ ≤ M)
    {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) :
    |complexStepDiff f x h - (deriv f (x : ℂ)).re| ≤ (M / 6) * h ^ 2 := by
  rw [complexStepDiff_sub_eq_integral hR hf hreal (abs_pos.mp hh0) hhR, abs_div]
  have hM_nonneg : 0 ≤ M := (norm_nonneg _).trans (hM (x : ℂ) (Metric.mem_ball_self hR))
  have hint_norm : ‖∫ t in (0 : ℝ)..h, ((h - t) ^ 2 / 2) •
        (Complex.I ^ 3 * iteratedDeriv 3 f ((x : ℂ) + (t : ℂ) * Complex.I))‖ ≤
      |∫ t in (0 : ℝ)..h, ((h - t) ^ 2 / 2) * M| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ (h - t) ^ 2 / 2 * M).intervalIntegrable 0 h)
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with t ht
    have hz := add_ofReal_mul_I_mem_ball (x := x)
      ((abs_le_of_mem_uIcc_zero (Set.uIoc_subset_uIcc ht)).trans_lt hhR)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_pow,
      Complex.norm_I, one_pow, one_mul]
    exact mul_le_mul_of_nonneg_left (hM _ hz) (by positivity)
  have hint_calc : (∫ t in (0 : ℝ)..h, ((h - t) ^ 2 / 2) * M) = (h ^ 3 / 6) * M := by
    rw [intervalIntegral.integral_mul_const]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) h,
        HasDerivAt (fun s : ℝ ↦ -(h - s) ^ 3 / 6) ((h - t) ^ 2 / 2) t := fun t _ ↦ by
      have hsub : HasDerivAt (fun s : ℝ ↦ h - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub h
      convert (hsub.pow 3).neg.div_const 6 using 1; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun s : ℝ ↦ (h - s) ^ 2 / 2).intervalIntegrable 0 h)]; ring
  have habs_int : |∫ t in (0 : ℝ)..h, ((h - t) ^ 2 / 2) * M| = (M / 6) * |h| ^ 3 := by
    rw [hint_calc, abs_mul, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6),
      abs_of_nonneg hM_nonneg]; ring
  have him_le := (Complex.abs_im_le_norm _).trans (hint_norm.trans_eq habs_int)
  exact (div_le_div_of_nonneg_right him_le hh0.le).trans_eq
    (by rw [← sq_abs h]; field_simp)

/-- Asymptotic $O(h^2)$ error estimate for complex-step differentiation of any `C^3` function
`f : ℂ → ℂ` at `x : ℝ` satisfying `IsRealOnRealScalar f`. -/
theorem complexStepDiff_sub_isBigO {f : ℂ → ℂ} {x : ℝ}
    (hf : ContDiffAt ℂ 3 f (x : ℂ)) (hreal : IsRealOnRealScalar f) :
    (fun h : ℝ ↦ complexStepDiff f x h - (deriv f (x : ℂ)).re)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  rcases hf.contDiffOn' le_rfl (by simp) with ⟨U, hU, hxU, hfU⟩
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at hfU
  rcases Metric.isOpen_iff.mp hU (x : ℂ) hxU with ⟨R, hR, hballU⟩
  set r : ℝ := R / 2; have hr : 0 < r := half_pos hR
  have hclosed_sub : Metric.closedBall (x : ℂ) r ⊆ U := fun z hz ↦
    hballU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hR)))
  have hcont3 : ContinuousOn (iteratedDeriv 3 f) U :=
    contDiffOn_zero.mp (contDiffOn_iteratedDeriv_of_isOpen hU hfU 3 le_rfl)
  obtain ⟨M, hM_closed⟩ := (isCompact_closedBall (x : ℂ) r).exists_bound_of_continuousOn
    (hcont3.mono hclosed_sub)
  refine Asymptotics.isBigO_iff.mpr ⟨M / 6, ?_⟩
  have hmem : {h : ℝ | |h| < r} ∈ 𝓝 (0 : ℝ) := by
    simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) hr
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with h hhR hh0
  have hbound := abs_complexStepDiff_sub_le hr
    (hfU.mono (Metric.ball_subset_closedBall.trans hclosed_sub))
    hreal (fun z hz ↦ hM_closed z (Metric.ball_subset_closedBall hz))
    (abs_pos.mpr (Set.mem_compl_singleton_iff.mp hh0)) hhR
  simpa [Real.norm_eq_abs, abs_sq] using hbound

/-- Asymptotic $O(h^2)$ error estimate for complex-step differentiation on an explicit open ball
`Metric.ball (x : ℂ) R`. -/
theorem complexStepDiff_sub_isBigO_on_ball {f : ℂ → ℂ} {x R : ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℂ 3 f (Metric.ball (x : ℂ) R))
    (hreal : IsRealOnRealScalar f) :
    (fun h : ℝ ↦ complexStepDiff f x h - (deriv f (x : ℂ)).re)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) :=
  complexStepDiff_sub_isBigO
    (hf.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))) hreal

end ConvergenceAndError

/-! ### Multivariate Partial Derivatives, Gradient, and Jacobian -/

section Multivariate

/-- The `i`-th partial complex-step finite-difference approximation
`Im(f(x + i h e_i)) / h` for a multivariate function `f : (ι → ℂ) → ℂ` at `x : ι → ℝ`. -/
noncomputable def complexStepPartial {ι : Type*} [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (x : ι → ℝ) (i : ι) (h : ℝ) : ℝ :=
  (f (Dynamics.ofRealVec x + ((h : ℂ) * Complex.I) • Pi.single i 1)).im / h

/-- Definitional equation for `NumericalAnalysis.complexStepPartial`. -/
theorem complexStepPartial_def {ι : Type*} [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (x : ι → ℝ) (i : ι) (h : ℝ) :
    complexStepPartial f x i h =
      (f (Dynamics.ofRealVec x + ((h : ℂ) * Complex.I) • Pi.single i 1)).im / h := rfl

/-- Evaluation formula for `NumericalAnalysis.complexStepPartial`. -/
@[simp, grind =]
theorem complexStepPartial_apply {ι : Type*} [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (x : ι → ℝ) (i : ι) (h : ℝ) :
    complexStepPartial f x i h =
      (f (Dynamics.ofRealVec x + ((h : ℂ) * Complex.I) • Pi.single i 1)).im / h := rfl

/-- The complex-step gradient approximation `(Im(f(x + i h e_i)) / h)_{i ∈ ι}` of
`f : (ι → ℂ) → ℂ` at `x : ι → ℝ` with step size `h : ℝ`. -/
noncomputable def complexStepGrad {ι : Type*} [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (x : ι → ℝ) (h : ℝ) : ι → ℝ :=
  fun i ↦ complexStepPartial f x i h

/-- Definitional equation for `NumericalAnalysis.complexStepGrad`. -/
theorem complexStepGrad_def {ι : Type*} [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (x : ι → ℝ) (h : ℝ) :
    complexStepGrad f x h = fun i ↦ complexStepPartial f x i h := rfl

/-- Coordinate evaluation of `NumericalAnalysis.complexStepGrad`. -/
@[simp, grind =]
theorem complexStepGrad_apply {ι : Type*} [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (x : ι → ℝ) (h : ℝ) (i : ι) :
    complexStepGrad f x h i = complexStepPartial f x i h := rfl

/-- The complex-step Jacobian matrix approximation of `u : (ι → ℂ) → (κ → ℂ)` at `x : ι → ℝ`
with step size `h : ℝ`, whose `(i, j)`-entry is `Im(u_i(x + i h e_j)) / h`. -/
noncomputable def complexStepJac {κ ι : Type*} [DecidableEq ι]
    (u : (ι → ℂ) → (κ → ℂ)) (x : ι → ℝ) (h : ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ complexStepPartial (fun z ↦ u z i) x j h

/-- Definitional equation for `NumericalAnalysis.complexStepJac`. -/
theorem complexStepJac_def {κ ι : Type*} [DecidableEq ι]
    (u : (ι → ℂ) → (κ → ℂ)) (x : ι → ℝ) (h : ℝ) :
    complexStepJac u x h = Matrix.of fun i j ↦ complexStepPartial (fun z ↦ u z i) x j h := rfl

/-- Entry formula for `NumericalAnalysis.complexStepJac`. -/
@[simp, grind =]
theorem complexStepJac_apply {κ ι : Type*} [DecidableEq ι]
    (u : (ι → ℂ) → (κ → ℂ)) (x : ι → ℝ) (h : ℝ) (i : κ) (j : ι) :
    complexStepJac u x h i j = complexStepPartial (fun z ↦ u z i) x j h := rfl

private def coordLine {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) (w : ℂ) : ι → ℂ :=
  Dynamics.ofRealVec x + (w - (x i : ℂ)) • Pi.single i 1

private lemma coordLine_eq_update {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) (w : ℂ) :
    coordLine x i w = Function.update (Dynamics.ofRealVec x) i w := by
  ext j; by_cases hj : j = i <;> simp [coordLine, hj]

private lemma coordLine_ofReal {ι : Type*} [DecidableEq ι] (x : ι → ℝ) (i : ι) :
    coordLine x i (x i : ℂ) = Dynamics.ofRealVec x := by simp [coordLine]

private lemma dist_coordLine_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) (w : ℂ) :
    dist (coordLine x i w) (Dynamics.ofRealVec x) = dist w (x i : ℂ) := by
  rw [dist_eq_norm, dist_eq_norm, coordLine, add_sub_cancel_left, norm_smul, Pi.norm_single,
    norm_one, mul_one]

private lemma hasDerivAt_coordLine {ι : Type*} [Finite ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) (w : ℂ) : HasDerivAt (coordLine x i) (Pi.single i 1) w := by
  rcases nonempty_fintype ι with ⟨_⟩
  have h1 := (hasDerivAt_const w (Dynamics.ofRealVec x)).add
    (((hasDerivAt_id w).sub (hasDerivAt_const w (x i : ℂ))).smul_const (Pi.single i 1))
  exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp)

private lemma contDiff_coordLine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : ι → ℝ) (i : ι) {n : WithTop ℕ∞} : ContDiff ℂ n (coordLine x i) := by
  have h : coordLine x i =
      fun w : ℂ ↦ Dynamics.ofRealVec x + (w - (x i : ℂ)) • Pi.single i 1 := rfl
  rw [h]; exact contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)

private lemma hasDerivAt_comp_coordLine {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {x : ι → ℝ} (i : ι)
    (hf : DifferentiableAt ℂ f (Dynamics.ofRealVec x)) :
    HasDerivAt (fun w : ℂ ↦ f (Function.update (Dynamics.ofRealVec x) i w))
      (fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)) (x i : ℂ) := by
  rcases nonempty_fintype ι with ⟨_⟩
  have hfd := hf.hasFDerivAt; rw [← coordLine_ofReal x i] at hfd
  exact ((hfd.comp_hasDerivAt (x i : ℂ) (hasDerivAt_coordLine x i (x i : ℂ))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun w ↦ congrArg f (coordLine_eq_update x i w).symm)).congr_deriv
    (by rw [coordLine_ofReal])

/-- Equivalence between `complexStepPartial` and scalar `complexStepDiff` along the `i`-th
coordinate slice. -/
theorem complexStepPartial_eq_complexStepDiff {ι : Type*} [DecidableEq ι]
    (f : (ι → ℂ) → ℂ) (x : ι → ℝ) (i : ι) (h : ℝ) :
    complexStepPartial f x i h =
      complexStepDiff (fun w : ℂ ↦ f (Function.update (Dynamics.ofRealVec x) i w)) (x i) h := by
  rw [complexStepPartial_apply, complexStepDiff_apply, ← coordLine_eq_update]; simp [coordLine]

private lemma iteratedDeriv_comp_coordLine {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {x : ι → ℝ} (i : ι) {U : Set (ι → ℂ)} (hU : IsOpen U) {n : ℕ}
    (hf : ContDiffOn ℂ n f U) :
    ∀ k ≤ n, ∀ w : ℂ, coordLine x i w ∈ U →
      iteratedDeriv k (f ∘ coordLine x i) w =
        iteratedFDeriv ℂ k f (coordLine x i w) (fun _ : Fin k ↦ Pi.single i 1) := by
  intro k; induction k with
  | zero => intro _ w _; simp
  | succ k ih =>
    intro hk w hw
    have hk_le : k ≤ n := Nat.le_of_succ_le hk
    have hopenV : IsOpen {u : ℂ | coordLine x i u ∈ U} :=
      (contDiff_coordLine (n := (0 : ℕ)) x i).continuous.isOpen_preimage U hU
    have hev : iteratedDeriv k (f ∘ coordLine x i) =ᶠ[𝓝 w]
        fun u : ℂ ↦ iteratedFDeriv ℂ k f (coordLine x i u) (fun _ : Fin k ↦ Pi.single i 1) := by
      filter_upwards [hopenV.mem_nhds hw] with u hu; exact ih hk_le u hu
    have hdiff_it : DifferentiableAt ℂ (iteratedFDeriv ℂ k f) (coordLine x i w) := by
      have hlt : ((k : ℕ) : WithTop ℕ∞) < (n : ℕ) := by exact_mod_cast hk
      have hdiff_within := ContDiffOn.differentiableOn_iteratedFDerivWithin hf hlt
        hU.uniqueDiffOn (coordLine x i w) hw
      have hev_it : iteratedFDerivWithin ℂ k f U =ᶠ[𝓝 (coordLine x i w)] iteratedFDeriv ℂ k f :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨U, hU.mem_nhds hw, fun u hu ↦ iteratedFDerivWithin_of_isOpen k hU hu⟩
      exact (hdiff_within.differentiableAt (hU.mem_nhds hw)).congr_of_eventuallyEq hev_it.symm
    have hcomp_deriv : HasDerivAt (fun u : ℂ ↦ iteratedFDeriv ℂ k f (coordLine x i u))
        (fderiv ℂ (iteratedFDeriv ℂ k f) (coordLine x i w) (Pi.single i 1)) w :=
      hdiff_it.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_coordLine x i w)
    let ev := ContinuousMultilinearMap.apply ℂ (fun _ : Fin k ↦ ι → ℂ) ℂ
      (fun _ : Fin k ↦ Pi.single i (1 : ℂ))
    have happly_deriv : HasDerivAt
        (fun u : ℂ ↦ iteratedFDeriv ℂ k f (coordLine x i u) (fun _ : Fin k ↦ Pi.single i 1))
        (iteratedFDeriv ℂ (k + 1) f (coordLine x i w) (fun _ : Fin (k + 1) ↦ Pi.single i 1))
        w := by
      rw [iteratedFDeriv_succ_apply_left]
      exact (ev.hasFDerivAt.comp_hasDerivAt w hcomp_deriv).congr_deriv rfl
    rw [iteratedDeriv_succ, hev.deriv_eq, happly_deriv.deriv]

/-- First-order convergence of the partial complex-step derivative `complexStepPartial f x i`
along `𝓝[≠] 0` to `(fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)).re`. -/
theorem tendsto_complexStepPartial_nhdsNE {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {x : ι → ℝ}
    (hf : DifferentiableAt ℂ f (Dynamics.ofRealVec x))
    (hreal : Dynamics.IsRealOnReal f) (i : ι) :
    Filter.Tendsto (complexStepPartial f x i) (𝓝[≠] (0 : ℝ))
      (𝓝 (fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)).re) :=
  (tendsto_complexStepDiff_nhdsNE (hasDerivAt_comp_coordLine i hf)
    (isRealOnRealScalar_update hreal x i)).congr
    fun h ↦ (complexStepPartial_eq_complexStepDiff f x i h).symm

/-- Quantitative second-order Taylor remainder bound for `complexStepPartial`:
`|complexStepPartial f x i h - (fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)).re| ≤
(M / 6) * h ^ 2` whenever `f` is `ContDiffOn ℂ 3` on `Metric.ball (Dynamics.ofRealVec x) R` with
`‖iteratedFDeriv ℂ 3 f z‖ ≤ M` and `Dynamics.IsRealOnReal f`. -/
theorem abs_complexStepPartial_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {x : ι → ℝ} {R M : ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℂ 3 f (Metric.ball (Dynamics.ofRealVec x) R))
    (hreal : Dynamics.IsRealOnReal f)
    (hM : ∀ z ∈ Metric.ball (Dynamics.ofRealVec x) R, ‖iteratedFDeriv ℂ 3 f z‖ ≤ M)
    (i : ι) {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) :
    |complexStepPartial f x i h - (fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)).re| ≤
      (M / 6) * h ^ 2 := by
  let g : ℂ → ℂ := fun w ↦ f (Function.update (Dynamics.ofRealVec x) i w)
  have hg_eq : g = f ∘ coordLine x i := funext fun w ↦ congrArg f (coordLine_eq_update x i w).symm
  have hg_cd : ContDiffOn ℂ 3 g (Metric.ball (x i : ℂ) R) := by
    rw [hg_eq]; refine hf.comp (contDiff_coordLine x i).contDiffOn fun w hw ↦ ?_
    rw [Metric.mem_ball, dist_coordLine_eq]; exact Metric.mem_ball.mp hw
  have hg_M : ∀ w ∈ Metric.ball (x i : ℂ) R, ‖iteratedDeriv 3 g w‖ ≤ M := fun w hw ↦ by
    have hw' : coordLine x i w ∈ Metric.ball (Dynamics.ofRealVec x) R := by
      rw [Metric.mem_ball, dist_coordLine_eq]; exact Metric.mem_ball.mp hw
    rw [hg_eq, iteratedDeriv_comp_coordLine i Metric.isOpen_ball hf 3 le_rfl w hw']
    exact (ContinuousMultilinearMap.le_opNorm _ _).trans (by simp [Pi.norm_single, hM _ hw'])
  have hf_at := (hf.differentiableOn (by norm_num) _ (Metric.mem_ball_self hR)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hbound := abs_complexStepDiff_sub_le hR hg_cd (isRealOnRealScalar_update hreal x i)
    hg_M hh0 hhR
  rwa [← complexStepPartial_eq_complexStepDiff, (hasDerivAt_comp_coordLine i hf_at).deriv] at hbound

/-- Asymptotic $O(h^2)$ error estimate for `complexStepPartial`. -/
theorem complexStepPartial_sub_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {x : ι → ℝ} (hf : ContDiffAt ℂ 3 f (Dynamics.ofRealVec x))
    (hreal : Dynamics.IsRealOnReal f) (i : ι) :
    (fun h : ℝ ↦ complexStepPartial f x i h -
        (fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)).re)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  let g : ℂ → ℂ := fun w ↦ f (Function.update (Dynamics.ofRealVec x) i w)
  have hg_eq : g = f ∘ coordLine x i := funext fun w ↦ congrArg f (coordLine_eq_update x i w).symm
  have hg_cd : ContDiffAt ℂ 3 g (x i : ℂ) := by
    rw [hg_eq]; have hf' : ContDiffAt ℂ 3 f (coordLine x i (x i : ℂ)) := by rwa [coordLine_ofReal]
    exact hf'.comp (x i : ℂ) (contDiff_coordLine x i).contDiffAt
  have ho := complexStepDiff_sub_isBigO hg_cd (isRealOnRealScalar_update hreal x i)
  refine ho.congr_left fun h ↦ ?_
  rw [← complexStepPartial_eq_complexStepDiff,
    (hasDerivAt_comp_coordLine i (hf.differentiableAt (by norm_num))).deriv]

/-- First-order convergence of `complexStepGrad f x` along `𝓝[≠] 0` to the coordinatewise real
gradient `(fun i ↦ (fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)).re)`. -/
theorem tendsto_complexStepGrad_nhdsNE {ι : Type*} [Finite ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {x : ι → ℝ} (hf : DifferentiableAt ℂ f (Dynamics.ofRealVec x))
    (hreal : Dynamics.IsRealOnReal f) :
    Filter.Tendsto (complexStepGrad f x) (𝓝[≠] (0 : ℝ))
      (𝓝 (fun i ↦ (fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)).re)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_complexStepPartial_nhdsNE hf hreal i

/-- Entrywise second-order Taylor remainder bound for `complexStepGrad`. -/
theorem abs_complexStepGrad_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {x : ι → ℝ} {R M : ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℂ 3 f (Metric.ball (Dynamics.ofRealVec x) R))
    (hreal : Dynamics.IsRealOnReal f)
    (hM : ∀ z ∈ Metric.ball (Dynamics.ofRealVec x) R, ‖iteratedFDeriv ℂ 3 f z‖ ≤ M)
    {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) (i : ι) :
    |complexStepGrad f x h i - (fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)).re| ≤
      (M / 6) * h ^ 2 :=
  abs_complexStepPartial_sub_le hR hf hreal hM i hh0 hhR

/-- Sup-norm second-order Taylor remainder bound for `complexStepGrad` on finite index types. -/
theorem norm_complexStepGrad_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {x : ι → ℝ} {R M : ℝ}
    (hR : 0 < R) (hf : ContDiffOn ℂ 3 f (Metric.ball (Dynamics.ofRealVec x) R))
    (hreal : Dynamics.IsRealOnReal f)
    (hM : ∀ z ∈ Metric.ball (Dynamics.ofRealVec x) R, ‖iteratedFDeriv ℂ 3 f z‖ ≤ M)
    {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) :
    ‖complexStepGrad f x h -
        (fun i ↦ (fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)).re)‖ ≤
      (M / 6) * h ^ 2 := by
  have hM_nonneg := (norm_nonneg _).trans (hM (Dynamics.ofRealVec x) (Metric.mem_ball_self hR))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  simpa [Real.norm_eq_abs] using abs_complexStepGrad_sub_le hR hf hreal hM hh0 hhR i

/-- Asymptotic $O(h^2)$ sup-norm error estimate for `complexStepGrad`. -/
theorem complexStepGrad_sub_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℂ) → ℂ} {x : ι → ℝ} (hf : ContDiffAt ℂ 3 f (Dynamics.ofRealVec x))
    (hreal : Dynamics.IsRealOnReal f) :
    (fun h : ℝ ↦ complexStepGrad f x h -
        (fun i ↦ (fderiv ℂ f (Dynamics.ofRealVec x) (Pi.single i 1)).re))
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  simpa using Asymptotics.isBigO_pi.mpr fun i ↦ complexStepPartial_sub_isBigO hf hreal i

/-- First-order convergence of the complex-step Jacobian `complexStepJac u x` along `𝓝[≠] 0` to
the real Jacobian `(Dynamics.jac u (Dynamics.ofRealVec x)).map Complex.re`. -/
theorem tendsto_complexStepJac_nhdsNE {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℂ) → (ι → ℂ)} {x : ι → ℝ}
    (hu : DifferentiableAt ℂ u (Dynamics.ofRealVec x)) (hreal : Dynamics.IsRealVecOnReal u) :
    Filter.Tendsto (complexStepJac u x) (𝓝[≠] (0 : ℝ))
      (𝓝 ((Dynamics.jac u (Dynamics.ofRealVec x)).map Complex.re)) := by
  refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
  have hui : DifferentiableAt ℂ (fun z ↦ u z i) (Dynamics.ofRealVec x) :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i).differentiableAt.comp _ hu
  have htend := tendsto_complexStepPartial_nhdsNE hui (hreal i) j
  rwa [← Dynamics.jac_apply_eq_fderiv_coord hu i j] at htend

/-- Entrywise second-order Taylor remainder bound for `complexStepJac`: for all `i, j : ι` and
`0 < |h| < R`,
`|complexStepJac u x h i j - (Dynamics.jac u (Dynamics.ofRealVec x) i j).re| ≤ (M / 6) * h ^ 2`.
-/
theorem abs_complexStepJac_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℂ) → (ι → ℂ)} {x : ι → ℝ} {R M : ℝ}
    (hR : 0 < R) (hu : ContDiffOn ℂ 3 u (Metric.ball (Dynamics.ofRealVec x) R))
    (hreal : Dynamics.IsRealVecOnReal u)
    (hM : ∀ z ∈ Metric.ball (Dynamics.ofRealVec x) R, ‖iteratedFDeriv ℂ 3 u z‖ ≤ M)
    (i j : ι) {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) :
    |complexStepJac u x h i j - (Dynamics.jac u (Dynamics.ofRealVec x) i j).re| ≤
      (M / 6) * h ^ 2 := by
  let projI : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i
  have hui_cd : ContDiffOn ℂ 3 (fun z ↦ u z i) (Metric.ball (Dynamics.ofRealVec x) R) :=
    projI.contDiff.comp_contDiffOn hu
  have hui_M : ∀ z ∈ Metric.ball (Dynamics.ofRealVec x) R,
      ‖iteratedFDeriv ℂ 3 (fun w ↦ u w i) z‖ ≤ M := fun z hz ↦ by
    have hcomp : iteratedFDeriv ℂ 3 (projI ∘ u) z =
        projI.compContinuousMultilinearMap (iteratedFDeriv ℂ 3 u z) :=
      projI.iteratedFDeriv_comp_left (hu.contDiffAt (Metric.isOpen_ball.mem_nhds hz)) (by norm_num)
    change ‖iteratedFDeriv ℂ 3 (projI ∘ u) z‖ ≤ M; rw [hcomp]
    have hproj_norm : ‖projI‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simpa [projI] using norm_le_pi_norm v i
    exact (ContinuousLinearMap.norm_compContinuousMultilinearMap_le projI _).trans
      ((mul_le_mul hproj_norm (hM z hz) (norm_nonneg _) zero_le_one).trans_eq (one_mul M))
  have hu_at := (hu.differentiableOn (by norm_num) _ (Metric.mem_ball_self hR)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hbound := abs_complexStepPartial_sub_le hR hui_cd (hreal i) hui_M j hh0 hhR
  rwa [← Dynamics.jac_apply_eq_fderiv_coord hu_at i j] at hbound

/-- Entrywise asymptotic $O(h^2)$ error estimate for `complexStepJac`. -/
theorem complexStepJac_entry_sub_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℂ) → (ι → ℂ)} {x : ι → ℝ} (hu : ContDiffAt ℂ 3 u (Dynamics.ofRealVec x))
    (hreal : Dynamics.IsRealVecOnReal u) (i j : ι) :
    (fun h : ℝ ↦ complexStepJac u x h i j - (Dynamics.jac u (Dynamics.ofRealVec x) i j).re)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  let projI : (ι → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι ↦ ℂ) i
  have hui_cd : ContDiffAt ℂ 3 (fun z ↦ u z i) (Dynamics.ofRealVec x) :=
    projI.contDiff.contDiffAt.comp (Dynamics.ofRealVec x) hu
  have ho := complexStepPartial_sub_isBigO hui_cd (hreal i) j
  refine ho.congr_left fun h ↦ ?_
  rw [complexStepJac_apply,
    Dynamics.jac_apply_eq_fderiv_coord (hu.differentiableAt (by norm_num)) i j]

/-- Operator-norm second-order Taylor remainder bound for `complexStepJac`:
`‖complexStepJac u x h - (Dynamics.jac u (Dynamics.ofRealVec x)).map Complex.re‖ ≤
(Fintype.card ι : ℝ) * ((M / 6) * h ^ 2)` for all `0 < |h| < R`. -/
theorem norm_complexStepJac_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℂ) → (ι → ℂ)} {x : ι → ℝ} {R M : ℝ}
    (hR : 0 < R) (hu : ContDiffOn ℂ 3 u (Metric.ball (Dynamics.ofRealVec x) R))
    (hreal : Dynamics.IsRealVecOnReal u)
    (hM : ∀ z ∈ Metric.ball (Dynamics.ofRealVec x) R, ‖iteratedFDeriv ℂ 3 u z‖ ≤ M)
    {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) :
    ‖complexStepJac u x h - (Dynamics.jac u (Dynamics.ofRealVec x)).map Complex.re‖ ≤
      (Fintype.card ι : ℝ) * ((M / 6) * h ^ 2) := by
  have hM_nonneg := (norm_nonneg _).trans (hM (Dynamics.ofRealVec x) (Metric.mem_ball_self hR))
  rw [Matrix.linfty_opNorm_eq_opNorm]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  simp only [ContinuousLinearMap.coe_mk', Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
  calc
    ‖∑ j : ι, (complexStepJac u x h -
        (Dynamics.jac u (Dynamics.ofRealVec x)).map Complex.re) i j * v j‖
      ≤ ∑ j : ι, ‖(complexStepJac u x h -
          (Dynamics.jac u (Dynamics.ofRealVec x)).map Complex.re) i j * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, ((M / 6) * h ^ 2) * ‖v‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]; refine mul_le_mul ?_ (norm_le_pi_norm v j) (norm_nonneg _) (by positivity)
        simpa [Matrix.sub_apply, Matrix.map_apply, Real.norm_eq_abs] using
          abs_complexStepJac_sub_le hR hu hreal hM i j hh0 hhR
    _ = (Fintype.card ι : ℝ) * ((M / 6) * h ^ 2) * ‖v‖ := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Asymptotic $O(h^2)$ error estimate for `complexStepJac` in the operator norm. -/
theorem complexStepJac_sub_isBigO {ι : Type*} [Fintype ι] [DecidableEq ι]
    {u : (ι → ℂ) → (ι → ℂ)} {x : ι → ℝ} (hu : ContDiffAt ℂ 3 u (Dynamics.ofRealVec x))
    (hreal : Dynamics.IsRealVecOnReal u) :
    (fun h : ℝ ↦ complexStepJac u x h - (Dynamics.jac u (Dynamics.ofRealVec x)).map Complex.re)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  rcases hu.contDiffOn' le_rfl (by simp) with ⟨U, hU, hxU, huU⟩
  rw [Set.insert_eq_of_mem (Set.mem_univ _), Set.univ_inter] at huU
  rcases Metric.isOpen_iff.mp hU (Dynamics.ofRealVec x) hxU with ⟨R, hR, hballU⟩
  set r : ℝ := R / 2; have hr : 0 < r := half_pos hR
  have hclosed_sub : Metric.closedBall (Dynamics.ofRealVec x) r ⊆ U := fun z hz ↦
    hballU (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt (half_lt_self hR)))
  have hcont3 : ContinuousOn (iteratedFDeriv ℂ 3 u) U :=
    (huU.continuousOn_iteratedFDerivWithin le_rfl hU.uniqueDiffOn).congr
      fun z hz ↦ (iteratedFDerivWithin_of_isOpen 3 hU hz).symm
  obtain ⟨M, hM_closed⟩ :=
    (isCompact_closedBall (Dynamics.ofRealVec x) r).exists_bound_of_continuousOn
      (hcont3.mono hclosed_sub)
  refine Asymptotics.isBigO_iff.mpr ⟨(Fintype.card ι : ℝ) * (M / 6), ?_⟩
  have hmem : {h : ℝ | |h| < r} ∈ 𝓝 (0 : ℝ) := by
    simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (0 : ℝ) hr
  filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with h hhR hh0
  have hbound := norm_complexStepJac_sub_le hr
    (huU.mono (Metric.ball_subset_closedBall.trans hclosed_sub))
    hreal (fun z hz ↦ hM_closed z (Metric.ball_subset_closedBall hz))
    (abs_pos.mpr (Set.mem_compl_singleton_iff.mp hh0)) hhR
  simpa [Real.norm_eq_abs, abs_sq, mul_assoc] using hbound

end Multivariate

/-! ### Frozen-Parameter (`Boxed-Control`) Complex-Step Chain Rule -/

section FrozenParameter

private lemma fderiv_comp_left_pair {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {H : (ι → ℂ) × (κ → ℂ) → ℂ} {x : ι → ℝ} {u₀ : κ → ℝ}
    (hH : DifferentiableAt ℂ H (Dynamics.ofRealVec x, Dynamics.ofRealVec u₀)) (i : ι) :
    fderiv ℂ (fun z : ι → ℂ ↦ H (z, Dynamics.ofRealVec u₀)) (Dynamics.ofRealVec x)
        (Pi.single i 1) =
      fderiv ℂ H (Dynamics.ofRealVec x, Dynamics.ofRealVec u₀) (Pi.single i 1, 0) := by
  rcases nonempty_fintype ι with ⟨_⟩
  rcases nonempty_fintype κ with ⟨_⟩
  have hpair : HasFDerivAt (fun z : ι → ℂ ↦ (z, Dynamics.ofRealVec u₀))
      ((ContinuousLinearMap.id ℂ (ι → ℂ)).prod (0 : (ι → ℂ) →L[ℂ] (κ → ℂ)))
      (Dynamics.ofRealVec x) :=
    (hasFDerivAt_id (Dynamics.ofRealVec x)).prodMk (hasFDerivAt_const _ _)
  have hfd : fderiv ℂ (fun z : ι → ℂ ↦ H (z, Dynamics.ofRealVec u₀)) (Dynamics.ofRealVec x) =
      (fderiv ℂ H (Dynamics.ofRealVec x, Dynamics.ofRealVec u₀)).comp
        ((ContinuousLinearMap.id ℂ (ι → ℂ)).prod (0 : (ι → ℂ) →L[ℂ] (κ → ℂ))) :=
    (hH.hasFDerivAt.comp (Dynamics.ofRealVec x) hpair).fderiv
  rw [hfd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply]

/-- Frozen-parameter (`boxed-control`) complex-step chain rule: for any potentially discontinuous or
non-differentiable parameter map `uStar : (ι → ℝ) → (κ → ℝ)`, freezing `u₀ = uStar x` before
complex-perturbing `x` recovers the partial derivative `∂_{x_i} H(x, uStar x)` at `O(h^2)`
accuracy as `h → 0` (`h ≠ 0`). -/
theorem complexStepPartial_frozen_param {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    {H : (ι → ℂ) × (κ → ℂ) → ℂ} (uStar : (ι → ℝ) → (κ → ℝ))
    (hreal : ∀ (x' : ι → ℝ) (u' : κ → ℝ),
      (H (Dynamics.ofRealVec x', Dynamics.ofRealVec u')).im = 0)
    {x : ι → ℝ}
    (hH_slice : ContDiffAt ℂ 3 (fun z : ι → ℂ ↦ H (z, Dynamics.ofRealVec (uStar x)))
      (Dynamics.ofRealVec x))
    (hH_joint : DifferentiableAt ℂ H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)))
    (i : ι) :
    (fun h : ℝ ↦
      complexStepPartial (fun z ↦ H (z, Dynamics.ofRealVec (uStar x))) x i h -
        (fderiv ℂ H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x))
          (Pi.single i 1, 0)).re)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have ho := complexStepPartial_sub_isBigO hH_slice (fun x' ↦ hreal x' (uStar x)) i
  rwa [fderiv_comp_left_pair hH_joint i] at ho

/-- Frozen-parameter (`boxed-control`) complex-step chain rule from joint `ContDiffAt ℂ 3`
regularity of `H` at `(Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x))`, requiring no
continuity or differentiability on `uStar`. -/
theorem complexStepPartial_frozen_param_of_joint_contDiffAt {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {H : (ι → ℂ) × (κ → ℂ) → ℂ} (uStar : (ι → ℝ) → (κ → ℝ))
    (hreal : ∀ (x' : ι → ℝ) (u' : κ → ℝ),
      (H (Dynamics.ofRealVec x', Dynamics.ofRealVec u')).im = 0)
    {x : ι → ℝ}
    (hH : ContDiffAt ℂ 3 H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)))
    (i : ι) :
    (fun h : ℝ ↦
      complexStepPartial (fun z ↦ H (z, Dynamics.ofRealVec (uStar x))) x i h -
        (fderiv ℂ H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x))
          (Pi.single i 1, 0)).re)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have hslice : ContDiffAt ℂ 3 (fun z : ι → ℂ ↦ H (z, Dynamics.ofRealVec (uStar x)))
      (Dynamics.ofRealVec x) :=
    hH.comp (Dynamics.ofRealVec x) (contDiffAt_id.prodMk contDiffAt_const)
  exact complexStepPartial_frozen_param uStar hreal hslice (hH.differentiableAt (by norm_num)) i

/-- Quantitative `(M / 6) * h ^ 2` error bound for frozen-parameter complex-step differentiation
without any regularity assumption on `uStar`. -/
theorem abs_complexStepPartial_frozen_param_sub_le {ι κ : Type*}
    [Fintype ι] [Fintype κ] [DecidableEq ι]
    {H : (ι → ℂ) × (κ → ℂ) → ℂ} (uStar : (ι → ℝ) → (κ → ℝ))
    (hreal : ∀ (x' : ι → ℝ) (u' : κ → ℝ),
      (H (Dynamics.ofRealVec x', Dynamics.ofRealVec u')).im = 0)
    {x : ι → ℝ} {R M : ℝ} (hR : 0 < R)
    (hH : ContDiffOn ℂ 3 H
      (Metric.ball (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)) R))
    (hM : ∀ p ∈ Metric.ball (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)) R,
      ‖iteratedFDeriv ℂ 3 H p‖ ≤ M)
    (i : ι) {h : ℝ} (hh0 : 0 < |h|) (hhR : |h| < R) :
    |complexStepPartial (fun z ↦ H (z, Dynamics.ofRealVec (uStar x))) x i h -
        (fderiv ℂ H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x))
          (Pi.single i 1, 0)).re| ≤
      (M / 6) * h ^ 2 := by
  let L : (ι → ℂ) →L[ℂ] (ι → ℂ) × (κ → ℂ) :=
    (ContinuousLinearMap.id ℂ (ι → ℂ)).prod (0 : (ι → ℂ) →L[ℂ] (κ → ℂ))
  let g : (ι → ℂ) →ᴬ[ℂ] (ι → ℂ) × (κ → ℂ) :=
    { toFun := fun z ↦ (z, Dynamics.ofRealVec (uStar x)), linear := L,
      map_vadd' := fun z v ↦ by ext <;> simp [L], cont := continuous_id.prodMk continuous_const }
  have hg_ball : ∀ z ∈ Metric.ball (Dynamics.ofRealVec x) R,
      g z ∈ Metric.ball (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)) R := fun z hz ↦ by
    change dist (z, Dynamics.ofRealVec (uStar x))
      (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)) < R
    rw [Prod.dist_eq, dist_self]; exact max_lt (Metric.mem_ball.mp hz) hR
  have hslice_cd : ContDiffOn ℂ 3 (fun z ↦ H (z, Dynamics.ofRealVec (uStar x)))
      (Metric.ball (Dynamics.ofRealVec x) R) :=
    hH.comp (contDiff_id.prodMk contDiff_const).contDiffOn hg_ball
  have hslice_M : ∀ z ∈ Metric.ball (Dynamics.ofRealVec x) R,
      ‖iteratedFDeriv ℂ 3 (fun w ↦ H (w, Dynamics.ofRealVec (uStar x))) z‖ ≤ M := fun z hz ↦ by
    have hts := (hH.ftaylorSeriesWithin Metric.isOpen_ball.uniqueDiffOn).comp_continuousAffineMap g
    have h1 := ((hts.mono hg_ball).eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl
      Metric.isOpen_ball.uniqueDiffOn hz).symm
    change iteratedFDerivWithin ℂ 3 (H ∘ g) (Metric.ball (Dynamics.ofRealVec x) R) z =
      (iteratedFDerivWithin ℂ 3 H (Metric.ball (Dynamics.ofRealVec x,
        Dynamics.ofRealVec (uStar x)) R) (g z)).compContinuousLinearMap (fun _ ↦ L) at h1
    rw [iteratedFDerivWithin_of_isOpen 3 Metric.isOpen_ball hz,
      iteratedFDerivWithin_of_isOpen 3 Metric.isOpen_ball (hg_ball z hz)] at h1
    change ‖iteratedFDeriv ℂ 3 (H ∘ g) z‖ ≤ M; rw [h1]
    have hL_norm : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
      simp [L, Prod.norm_def]
    have hprod : (∏ _j : Fin 3, ‖L‖) ≤ 1 := by
      simpa using (pow_le_pow_left₀ (norm_nonneg L) hL_norm 3)
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_mul (hM _ (hg_ball z hz)) hprod (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
        ((norm_nonneg _).trans (hM _ (hg_ball z hz)))).trans_eq (mul_one M))
  have hH_at := (hH.differentiableOn (by norm_num) _ (Metric.mem_ball_self hR)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))
  have hbound := abs_complexStepPartial_sub_le hR hslice_cd (fun x' ↦ hreal x' (uStar x))
    hslice_M i hh0 hhR
  rwa [fderiv_comp_left_pair hH_at i] at hbound

/-- First-order convergence of frozen-parameter complex-step differentiation. -/
theorem tendsto_complexStepPartial_frozen_param_nhdsNE {ι κ : Type*}
    [Finite ι] [Finite κ] [DecidableEq ι]
    {H : (ι → ℂ) × (κ → ℂ) → ℂ} (uStar : (ι → ℝ) → (κ → ℝ))
    (hreal : ∀ (x' : ι → ℝ) (u' : κ → ℝ),
      (H (Dynamics.ofRealVec x', Dynamics.ofRealVec u')).im = 0)
    {x : ι → ℝ} (hH : DifferentiableAt ℂ H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)))
    (i : ι) :
    Filter.Tendsto (complexStepPartial (fun z ↦ H (z, Dynamics.ofRealVec (uStar x))) x i)
      (𝓝[≠] (0 : ℝ))
      (𝓝 (fderiv ℂ H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x))
        (Pi.single i 1, 0)).re) := by
  rcases nonempty_fintype ι with ⟨_⟩; rcases nonempty_fintype κ with ⟨_⟩
  have hslice_diff : DifferentiableAt ℂ (fun z : ι → ℂ ↦ H (z, Dynamics.ofRealVec (uStar x)))
      (Dynamics.ofRealVec x) :=
    hH.comp (Dynamics.ofRealVec x) (differentiableAt_id.prodMk (differentiableAt_const _))
  have htend := tendsto_complexStepPartial_nhdsNE hslice_diff (fun x' ↦ hreal x' (uStar x)) i
  rwa [fderiv_comp_left_pair hH i] at htend

/-- Hamiltonian specialization of the frozen-parameter complex-step chain rule recovering
`Dynamics.gradTheta H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)) i` at `O(h^2)`
accuracy. -/
theorem complexStepPartial_frozen_param_gradTheta {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} (uStar : (ι → ℝ) → (ι → ℝ))
    (hreal : ∀ (x' u' : ι → ℝ), (H (Dynamics.ofRealVec x', Dynamics.ofRealVec u')).im = 0)
    {x : ι → ℝ} (hH : ContDiffAt ℂ 3 H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)))
    (i : ι) :
    (fun h : ℝ ↦
      complexStepPartial (fun z ↦ H (z, Dynamics.ofRealVec (uStar x))) x i h -
        (Dynamics.gradTheta H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)) i).re)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  simpa [Dynamics.gradTheta_apply] using
    complexStepPartial_frozen_param_of_joint_contDiffAt uStar hreal hH i

/-- Pontryagin / envelope chain rule: if `uC : (ι → ℂ) → (ι → ℂ)` is a differentiable
complexification of `uStar` around `x` satisfying the stationarity condition
`Dynamics.gradAction H (Dynamics.ofRealVec x, uC (Dynamics.ofRealVec x)) = 0`, then the
frozen-parameter complex-step derivative recovers the total derivative of `z ↦ H (z, uC z)` at
`O(h^2)` accuracy without differentiating `uC`. -/
theorem complexStepPartial_frozen_param_stationary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : (ι → ℂ) × (ι → ℂ) → ℂ} (uStar : (ι → ℝ) → (ι → ℝ)) (uC : (ι → ℂ) → (ι → ℂ))
    (hreal : ∀ (x' u' : ι → ℝ), (H (Dynamics.ofRealVec x', Dynamics.ofRealVec u')).im = 0)
    {x : ι → ℝ} (hu_eq : uC (Dynamics.ofRealVec x) = Dynamics.ofRealVec (uStar x))
    (hH : ContDiffAt ℂ 3 H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)))
    (huC : DifferentiableAt ℂ uC (Dynamics.ofRealVec x))
    (hstat : Dynamics.gradAction H (Dynamics.ofRealVec x, Dynamics.ofRealVec (uStar x)) = 0)
    (i : ι) :
    (fun h : ℝ ↦
      complexStepPartial (fun z ↦ H (z, Dynamics.ofRealVec (uStar x))) x i h -
        (fderiv ℂ (fun z ↦ H (z, uC z)) (Dynamics.ofRealVec x) (Pi.single i 1)).re)
      =O[𝓝[≠] (0 : ℝ)] (fun h : ℝ ↦ h ^ 2) := by
  have hH_at : DifferentiableAt ℂ H (Dynamics.ofRealVec x, uC (Dynamics.ofRealVec x)) := by
    rw [hu_eq]; exact hH.differentiableAt (by norm_num)
  have hchain := Dynamics.fderiv_comp_pair_eq hH_at
    (differentiableAt_fun_id : DifferentiableAt ℂ (fun w : ι → ℂ ↦ w) (Dynamics.ofRealVec x))
    huC (Pi.single i 1)
  rw [hu_eq, hstat, fderiv_fun_id] at hchain
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    ContinuousLinearMap.id_apply, Pi.single_apply, mul_boole, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hchain
  have ho := complexStepPartial_frozen_param_gradTheta uStar hreal hH i
  rwa [← hchain] at ho

end FrozenParameter

/-! ### Non-Holomorphic and Piecewise Switching Sharpness Counterexamples -/

section Counterexamples

/-- Non-holomorphic sharpness counterexample: `f(z) = Re(z)` satisfies `IsRealOnRealScalar f`
and has smooth real restriction with derivative `1` everywhere, yet is nowhere `ℂ`-differentiable
and satisfies `complexStepDiff f x h = 0 ≠ deriv (fun t : ℝ ↦ (f t).re) x` for all `x, h : ℝ`. -/
theorem exists_not_differentiable_complexStepDiff_ne_deriv :
    ∃ f : ℂ → ℂ, IsRealOnRealScalar f ∧
      (∀ x : ℝ, HasDerivAt (fun t : ℝ ↦ (f t).re) 1 x) ∧
      (∀ z : ℂ, ¬ DifferentiableAt ℂ f z) ∧
      (∀ x h : ℝ, complexStepDiff f x h = 0 ∧
        complexStepDiff f x h ≠ deriv (fun t : ℝ ↦ (f t).re) x) := by
  refine ⟨fun z : ℂ ↦ (z.re : ℂ), fun x ↦ by simp, ?_, ?_, ?_⟩
  · intro x
    exact (hasDerivAt_id x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp)
  · intro z hz
    set f' : ℂ := deriv (fun w : ℂ ↦ (w.re : ℂ)) z
    have hf'0 : HasDerivAt (fun w : ℂ ↦ (w.re : ℂ)) f' (z + ((0 : ℝ) : ℂ)) := by
      convert hz.hasDerivAt using 2; simp
    have hre_path : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ)) 1 0 :=
      (((hasDerivAt_const (0 : ℝ) z).add Complex.ofRealCLM.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv (by simp)
    have hre : HasDerivAt (fun t : ℝ ↦ ((z + (t : ℂ)).re : ℂ)) f' 0 :=
      (((hf'0.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) hre_path).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (one_smul ℂ f')
    have hf1 : f' = 1 := hre.unique
      ((((hasDerivAt_const (0 : ℝ) (z.re : ℂ)).add
        Complex.ofRealCLM.hasDerivAt).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv (by simp))
    have hf'I : HasDerivAt (fun w : ℂ ↦ (w.re : ℂ)) f' (z + ((0 : ℝ) : ℂ) * Complex.I) := by
      convert hz.hasDerivAt using 2; simp
    have him_path : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * Complex.I) Complex.I 0 :=
      (((hasDerivAt_const (0 : ℝ) z).add
        (Complex.ofRealCLM.hasDerivAt.smul_const Complex.I)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp)).congr_deriv (by simp)
    have him :
        HasDerivAt (fun t : ℝ ↦ ((z + (t : ℂ) * Complex.I).re : ℂ)) (Complex.I * f') 0 :=
      (((hf'I.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (0 : ℝ) him_path).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by simp [smul_eq_mul])
    have hfI : Complex.I * f' = 0 := him.unique
      ((hasDerivAt_const (0 : ℝ) (z.re : ℂ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun t ↦ by simp))
    rw [hf1, mul_one] at hfI; exact Complex.I_ne_zero hfI
  · intro x h
    change complexStepDiff (fun z : ℂ ↦ (z.re : ℂ)) x h = 0 ∧
      complexStepDiff (fun z : ℂ ↦ (z.re : ℂ)) x h ≠ deriv (fun t : ℝ ↦ ((t : ℂ)).re) x
    simp [complexStepDiff_apply]

private lemma one_add_mul_I_sq (h : ℝ) :
    ((1 : ℂ) + (h : ℂ) * Complex.I) ^ 2 =
      ((1 - h ^ 2 : ℝ) : ℂ) + ((2 * h : ℝ) : ℂ) * Complex.I := by
  rw [sq]; apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im] <;> ring

/-- Piecewise switching sharpness counterexample: for `H(z, u) = z ^ 2 + u * z` with the
threshold feedback law `uStar(x) = if 1 ≤ x ^ 2 then 1 else -1` (extended on `ℂ` by
`uComplex(z) = if 1 ≤ (z ^ 2).re then 1 else -1`), the objective `x ↦ H(x, uStar(x))` is
discontinuous at `x = 1`; unboxed complex perturbation `z = 1 + i h` crosses the switching
threshold for every `h ≠ 0` and yields `1`, whereas freezing `u₀ = uStar(1) = 1` recovers the exact
partial derivative `∂_z H(1, uStar(1)) = 3` for every `h ≠ 0`. -/
theorem exists_piecewise_switching_unboxed_ne_frozen :
    ∃ (H : ℂ → ℂ → ℂ) (uComplex : ℂ → ℂ) (uStar : ℝ → ℝ),
      (∀ x u : ℝ, (H x u).im = 0) ∧ (∀ x : ℝ, uComplex x = uStar x) ∧
      (¬ ContinuousAt (fun x : ℝ ↦ (H x (uStar x)).re) 1) ∧
      (∀ h : ℝ, h ≠ 0 → complexStepDiff (fun z ↦ H z (uComplex z)) 1 h = 1) ∧
      (∀ h : ℝ, h ≠ 0 → complexStepDiff (fun z ↦ H z (uStar 1)) 1 h = 3) ∧
      (deriv (fun z ↦ H z (uStar 1)) 1).re = 3 := by
  let H : ℂ → ℂ → ℂ := fun z u ↦ z ^ 2 + u * z
  let uComplex : ℂ → ℂ := fun z ↦ if 1 ≤ (z ^ 2).re then 1 else -1
  let uStar : ℝ → ℝ := fun x ↦ if 1 ≤ x ^ 2 then 1 else -1
  refine ⟨H, uComplex, uStar, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x u; dsimp only [H]
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_im]
  · intro x; have hre : ((x : ℂ) ^ 2).re = x ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    simp only [uComplex, uStar, hre]; split_ifs <;> simp
  · intro hcont
    have hlim : Filter.Tendsto (fun x : ℝ ↦ (H x (uStar x)).re) (𝓝 1) (𝓝 2) := by
      have h1 : (H (1 : ℂ) (uStar 1)).re = 2 := by dsimp only [H, uStar]; norm_num
      simpa [h1] using hcont.tendsto
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right Filter.atTop 2 tendsto_natCast_atTop_atTop)
      simpa using tendsto_const_nhds.sub h0
    have hval : ∀ n : ℕ, ((fun x : ℝ ↦ (H x (uStar x)).re) ∘
        fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) n =
        (1 - 1 / ((n : ℝ) + 2)) ^ 2 - (1 - 1 / ((n : ℝ) + 2)) := fun n ↦ by
      dsimp only [Function.comp_apply]; set xn : ℝ := 1 - 1 / ((n : ℝ) + 2)
      have hpos : 0 < (n : ℝ) + 2 := by positivity
      have hlt1 : xn < 1 := by dsimp [xn]; linarith [div_pos (zero_lt_one' ℝ) hpos]
      have hgt0 : 0 < xn := by
        dsimp [xn]; have hle : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by gcongr; linarith
        linarith
      have hu : uStar xn = -1 :=
        ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr (by nlinarith))
      rw [hu]; dsimp only [H]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, sq]; ring
    have hlim0 : Filter.Tendsto ((fun x : ℝ ↦ (H x (uStar x)).re) ∘
        fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 0) := by
      have hfn : ((fun x : ℝ ↦ (H x (uStar x)).re) ∘
          fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) =
          fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)) ^ 2 - (1 - 1 / ((n : ℝ) + 2)) := funext hval
      rw [hfn, ← (by norm_num : (1 : ℝ) ^ 2 - 1 = 0)]; exact (hsub.pow 2).sub hsub
    exact absurd (tendsto_nhds_unique hlim0 (hlim.comp hsub)) (by norm_num)
  · intro h hh
    have hre : (((1 : ℂ) + (h : ℂ) * Complex.I) ^ 2).re = 1 - h ^ 2 := by
      rw [one_add_mul_I_sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]; ring
    have hu : uComplex ((1 : ℂ) + (h : ℂ) * Complex.I) = -1 :=
      ite_eq_right_iff.mpr fun hle ↦ absurd (hre ▸ hle)
        (not_le.mpr (by have := sq_pos_of_ne_zero hh; linarith))
    rw [complexStepDiff_apply, Complex.ofReal_one, hu]
    have him : (H ((1 : ℂ) + (h : ℂ) * Complex.I) (-1)).im = h := by
      dsimp only [H]; rw [one_add_mul_I_sq]; simp only [Complex.add_im, Complex.mul_im,
        Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
    rw [him, div_self hh]
  · intro h hh
    rw [show uStar 1 = 1 by dsimp only [uStar]; norm_num, complexStepDiff_apply, Complex.ofReal_one]
    have him : (H ((1 : ℂ) + (h : ℂ) * Complex.I) (1 : ℂ)).im = 3 * h := by
      dsimp only [H]; rw [one_add_mul_I_sq]; simp only [Complex.add_im, Complex.mul_im,
        Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im]; ring
    rw [him, mul_div_cancel_right₀ _ hh]
  · have hu1 : uStar 1 = 1 := by dsimp only [uStar]; norm_num
    have hderiv : HasDerivAt (fun z : ℂ ↦ H z (uStar 1)) 3 1 :=
      ((hasDerivAt_pow 2 (1 : ℂ)).add ((hasDerivAt_id (1 : ℂ)).const_mul
        (1 : ℂ))).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
        simp [H, hu1]) |>.congr_deriv (by norm_num)
    rw [hderiv.deriv]; simp

end Counterexamples

end NumericalAnalysis
