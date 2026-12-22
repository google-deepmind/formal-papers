module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.Determinant
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv

/-!
# Explicit Jacobian and Hessian Matrix Calculus

This module develops explicit matrix representations of Fréchet derivatives and second-order
iterated Fréchet derivatives over finite-dimensional real coordinate spaces `ι → ℝ` and
Euclidean spaces `EuclideanSpace ℝ ι`.

## Main declarations

- `CalculusMatrix.jacobianMat`: explicit Jacobian matrix of `f : (ι → ℝ) → (κ → ℝ)` via `fderiv`.
- `CalculusMatrix.jacobianDetOf`: Jacobian determinant `(jacobianMat f x).det`.
- `CalculusMatrix.jacobianMat_comp`: matrix chain rule for compositions.
- `CalculusMatrix.jacobianMat_local_inv`: inverse-function matrix identity for local inverses.
- `CalculusMatrix.integral_image_eq_integral_abs_jacobianDetOf_smul`: change-of-variables bridge
  to Mathlib's `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul`.
- `CalculusMatrix.euclideanJacobianMat`, `CalculusMatrix.euclideanJacobianDetOf`: dual-carrier
  Jacobian matrix and determinant on `EuclideanSpace ℝ ι`.
- `CalculusMatrix.hessianMat`: explicit Hessian matrix of `f : (ι → ℝ) → ℝ` via
  `iteratedFDeriv ℝ 2`.
- `CalculusMatrix.isSymm_hessianMat`: Clairaut–Schwarz symmetry for `C²` functions.
- `CalculusMatrix.hessianMat_mulVec_dotProduct`: quadratic- and bilinear-form identity
  `(hessianMat f x *ᵥ v) ⬝ᵥ w = iteratedFDeriv ℝ 2 f x ![v, w]`.
- `CalculusMatrix.hessianMat_comp_affine`, `CalculusMatrix.hessianMat_comp`: affine and general
  `C²` Hessian chain rules.
- `CalculusMatrix.euclideanHessianMat`: dual-carrier Hessian matrix on `EuclideanSpace ℝ ι`,
  linked to `hessianMat` and Mathlib's `gradient`.

## References

* Alberto De Marchi, *Regularized Interior Point Methods for Constrained Optimization and
  Control*, arXiv:2210.15825 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology Matrix InnerProductSpace
open Filter MeasureTheory

namespace CalculusMatrix

private lemma fderiv_comp_cle_right {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] F) (f : F → G) (x : E) :
    fderiv ℝ (f ∘ e) x = (fderiv ℝ f (e x)).comp e.toContinuousLinearMap := by
  by_cases hf : DifferentiableAt ℝ f (e x)
  · rw [fderiv_comp x hf e.differentiableAt, e.fderiv]
  · have hcomp : ¬ DifferentiableAt ℝ (f ∘ e) x := by
      intro h
      have hsymm : DifferentiableAt ℝ (f ∘ e) (e.symm (e x)) := by
        simpa [e.symm_apply_apply] using h
      have h' : DifferentiableAt ℝ ((f ∘ e) ∘ e.symm) (e x) :=
        hsymm.comp (e x) e.symm.differentiableAt
      have heq : (f ∘ e) ∘ e.symm = f := by
        ext y
        simp
      rw [heq] at h'
      exact hf h'
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcomp]
    simp

private lemma toLp_pi_single {ι : Type*} [DecidableEq ι] (j : ι) :
    (WithLp.toLp 2 (Pi.single j (1 : ℝ)) : EuclideanSpace ℝ ι) = EuclideanSpace.single j 1 := by
  ext k
  simp [Pi.single_apply, PiLp.single_apply]

section JacobianPi

/-- Explicit Jacobian matrix of a map `f : (ι → ℝ) → (κ → ℝ)` at `x`, whose `(i, j)` entry is
the `i`-th coordinate of the Fréchet derivative `fderiv ℝ f x` applied to the `j`-th standard
basis vector `Pi.single j 1`. -/
noncomputable def jacobianMat {ι κ : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single j 1) i

theorem jacobianMat_def {ι κ : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    jacobianMat f x = Matrix.of fun i j ↦ fderiv ℝ f x (Pi.single j 1) i := by
  unfold jacobianMat
  rfl

@[simp, grind =]
theorem jacobianMat_apply {ι κ : Type*} [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) (i : κ) (j : ι) :
    jacobianMat f x i j = fderiv ℝ f x (Pi.single j 1) i := by
  rw [jacobianMat_def, Matrix.of_apply]

/-- `jacobianMat f x` coincides with Mathlib's standard-basis matrix `LinearMap.toMatrix'` of
the underlying linear map of `fderiv ℝ f x`. -/
theorem jacobianMat_eq_toMatrix' {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    jacobianMat f x = LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap := by
  ext i j
  simp [LinearMap.toMatrix'_apply]

/-- Matrix-vector multiplication by `jacobianMat f x` agrees with applying `fderiv ℝ f x`. -/
@[simp]
theorem jacobianMat_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x v : ι → ℝ) :
    jacobianMat f x *ᵥ v = fderiv ℝ f x v := by
  rw [jacobianMat_eq_toMatrix', LinearMap.toMatrix'_mulVec]
  rfl

/-- Each `(i, j)` entry of `jacobianMat f x` equals the coordinate partial derivative
`∂(f_i)/∂x_j` at `x` whenever `f` is differentiable at `x`. -/
theorem jacobianMat_entry_eq_deriv {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {f : (ι → ℝ) → (κ → ℝ)} {x : ι → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : κ) (j : ι) :
    jacobianMat f x i j = deriv (fun t : ℝ ↦ f (Function.update x j t) i) (x j) := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  have hupd : HasDerivAt (Function.update x j) (Pi.single j (1 : ℝ)) (x j) :=
    hasDerivAt_update x j (x j)
  have hf' : HasFDerivAt f (fderiv ℝ f x) (Function.update x j (x j)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (Function.update x j t))
      (fderiv ℝ f x (Pi.single j 1)) (x j) :=
    hf'.comp_hasDerivAt (x j) hupd
  have hcoord : HasDerivAt (fun t : ℝ ↦ f (Function.update x j t) i)
      (fderiv ℝ f x (Pi.single j 1) i) (x j) := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt (x j) hcomp
  rw [jacobianMat_apply, hcoord.deriv]

/-- The Jacobian matrix of a constant map vanishes identically. -/
@[simp]
theorem jacobianMat_const {ι κ : Type*} [DecidableEq ι]
    (c : κ → ℝ) (x : ι → ℝ) :
    jacobianMat (fun _ : ι → ℝ ↦ c) x = 0 := by
  ext i j
  simp

/-- The Jacobian matrix of the identity map is the identity matrix. -/
@[simp]
theorem jacobianMat_id {ι : Type*} [DecidableEq ι] (x : ι → ℝ) :
    jacobianMat (id : (ι → ℝ) → (ι → ℝ)) x = 1 := by
  ext i j
  simp [Matrix.one_apply, Pi.single_apply]

/-- The Jacobian matrix of an affine map `y ↦ A *ᵥ y + b` is the constant matrix `A`. -/
theorem jacobianMat_affine {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (b : κ → ℝ) (x : ι → ℝ) :
    jacobianMat (fun y : ι → ℝ ↦ A *ᵥ y + b) x = A := by
  have : Fintype κ := Fintype.ofFinite κ
  let L : (ι → ℝ) →L[ℝ] (κ → ℝ) := A.mulVecLin.toContinuousLinearMap
  have hL : HasFDerivAt (fun y : ι → ℝ ↦ A *ᵥ y + b) L x := by
    simpa [L] using L.hasFDerivAt.add_const b
  ext i j
  simp [hL.fderiv, L, Matrix.mulVec_single]

/-- Local congruence: if two maps agree on a neighborhood of `x`, they share the same Jacobian
matrix at `x`. -/
theorem jacobianMat_congr_eventuallyEq {ι κ : Type*} [DecidableEq ι]
    {f g : (ι → ℝ) → (κ → ℝ)} {x : ι → ℝ} (h : f =ᶠ[𝓝 x] g) :
    jacobianMat f x = jacobianMat g x := by
  ext i j
  simp [h.fderiv_eq]

/-- Linearity of the Jacobian matrix under pointwise addition of differentiable maps. -/
theorem jacobianMat_add {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {f g : (ι → ℝ) → (κ → ℝ)} {x : ι → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    jacobianMat (fun y ↦ f y + g y) x = jacobianMat f x + jacobianMat g x := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  ext i j
  simp [fderiv_fun_add hf hg]

/-- Linearity of the Jacobian matrix under pointwise subtraction of differentiable maps. -/
theorem jacobianMat_sub {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {f g : (ι → ℝ) → (κ → ℝ)} {x : ι → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    jacobianMat (fun y ↦ f y - g y) x = jacobianMat f x - jacobianMat g x := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  ext i j
  simp [fderiv_fun_sub hf hg]

/-- Negation rule for the Jacobian matrix. -/
theorem jacobianMat_neg {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    jacobianMat (fun y ↦ -f y) x = -jacobianMat f x := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  ext i j
  simp [fderiv_fun_neg]

/-- Scalar multiplication rule for the Jacobian matrix. -/
theorem jacobianMat_smul {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    (c : ℝ) (f : (ι → ℝ) → (κ → ℝ)) (x : ι → ℝ) :
    jacobianMat (fun y ↦ c • f y) x = c • jacobianMat f x := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  ext i j
  have hsmul : fderiv ℝ (fun y ↦ c • f y) x = c • fderiv ℝ f x :=
    congrFun (fderiv_const_smul_field c) x
  simp [hsmul]

/-- Matrix chain rule: the Jacobian matrix of `g ∘ f` at `x` is the matrix product
`jacobianMat g (f x) * jacobianMat f x`. -/
theorem jacobianMat_comp {ι κ μ : Type*} [Finite ι] [Fintype κ] [Finite μ]
    [DecidableEq ι] [DecidableEq κ] {g : (κ → ℝ) → (μ → ℝ)}
    {f : (ι → ℝ) → (κ → ℝ)} {x : ι → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jacobianMat (g ∘ f) x = jacobianMat g (f x) * jacobianMat f x := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype μ := Fintype.ofFinite μ
  rw [jacobianMat_eq_toMatrix', jacobianMat_eq_toMatrix', jacobianMat_eq_toMatrix']
  rw [fderiv_comp x hg hf]
  exact LinearMap.toMatrix'_comp (fderiv ℝ g (f x)).toLinearMap (fderiv ℝ f x).toLinearMap

/-- Left-inverse matrix identity for differentiable local inverses: if `g (f y) = y` near `x`,
then `jacobianMat g (f x) * jacobianMat f x = 1`. -/
theorem jacobianMat_mul_local_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x)
    (hinv : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    jacobianMat g (f x) * jacobianMat f x = 1 := by
  have hEq : (g ∘ f) =ᶠ[𝓝 x] id := hinv
  rw [← jacobianMat_comp hg hf, jacobianMat_congr_eventuallyEq hEq, jacobianMat_id]

/-- Inverse-function matrix identity: if `g` is a differentiable local left inverse of `f` near
`x`, then `jacobianMat g (f x) = (jacobianMat f x)⁻¹`. -/
theorem jacobianMat_local_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x)
    (hinv : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    jacobianMat g (f x) = (jacobianMat f x)⁻¹ :=
  (Matrix.inv_eq_left_inv (jacobianMat_mul_local_inv hg hf hinv)).symm

/-- Inverse-function matrix identity derived from a continuous local right inverse and an
invertible Fréchet derivative, without assuming differentiability of `g` a priori. -/
theorem jacobianMat_local_inv_of_continuousAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → (ι → ℝ)} {f' : (ι → ℝ) ≃L[ℝ] (ι → ℝ)} {x : ι → ℝ}
    (hg : ContinuousAt g (f x)) (hfg : ∀ᶠ y in 𝓝 (f x), f (g y) = y)
    (hgf : g (f x) = x) (hf : HasFDerivAt f (f' : (ι → ℝ) →L[ℝ] (ι → ℝ)) x) :
    jacobianMat g (f x) = (jacobianMat f x)⁻¹ := by
  have hf_gx : HasFDerivAt f (f' : (ι → ℝ) →L[ℝ] (ι → ℝ)) (g (f x)) := by rwa [hgf]
  have hg_diff : HasFDerivAt g (f'.symm : (ι → ℝ) →L[ℝ] (ι → ℝ)) (f x) :=
    hf_gx.of_local_left_inverse hg hfg
  have hmul : jacobianMat f x * jacobianMat g (f x) = 1 := by
    rw [jacobianMat_eq_toMatrix', jacobianMat_eq_toMatrix', hf.fderiv, hg_diff.fderiv]
    rw [← LinearMap.toMatrix'_comp]
    ext i j
    simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- Explicit Jacobian determinant of a map `f : (ι → ℝ) → (ι → ℝ)` at `x`, defined as
`(jacobianMat f x).det`. -/
noncomputable def jacobianDetOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : ℝ :=
  (jacobianMat f x).det

theorem jacobianDetOf_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    jacobianDetOf f x = (jacobianMat f x).det := by
  unfold jacobianDetOf
  rfl

/-- `jacobianDetOf f x` agrees with the coordinate-free determinant `(fderiv ℝ f x).det`. -/
theorem jacobianDetOf_eq_fderiv_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    jacobianDetOf f x = (fderiv ℝ f x).det := by
  rw [jacobianDetOf_def, jacobianMat_eq_toMatrix']
  exact LinearMap.det_toMatrix' (fderiv ℝ f x).toLinearMap

/-- The Jacobian determinant of the identity map is `1`. -/
@[simp]
theorem jacobianDetOf_id {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℝ) :
    jacobianDetOf (id : (ι → ℝ) → (ι → ℝ)) x = 1 := by
  simp [jacobianDetOf_def]

/-- The Jacobian determinant of an affine map `y ↦ A *ᵥ y + b` is `A.det`. -/
theorem jacobianDetOf_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (b : ι → ℝ) (x : ι → ℝ) :
    jacobianDetOf (fun y : ι → ℝ ↦ A *ᵥ y + b) x = A.det := by
  rw [jacobianDetOf_def, jacobianMat_affine]

/-- Multiplicativity of the Jacobian determinant under composition. -/
theorem jacobianDetOf_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g f : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    jacobianDetOf (g ∘ f) x = jacobianDetOf g (f x) * jacobianDetOf f x := by
  rw [jacobianDetOf_def, jacobianMat_comp hg hf, Matrix.det_mul,
    ← jacobianDetOf_def, ← jacobianDetOf_def]

/-- The Jacobian determinant of a locally invertible differentiable map is nonzero. -/
theorem jacobianDetOf_ne_zero_of_local_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x)
    (hinv : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    jacobianDetOf f x ≠ 0 := by
  intro hzero
  have hEq : (g ∘ f) =ᶠ[𝓝 x] id := hinv
  have h1 : jacobianDetOf g (f x) * jacobianDetOf f x = 1 := by
    rw [← jacobianDetOf_comp hg hf, jacobianDetOf_def,
      jacobianMat_congr_eventuallyEq hEq, jacobianMat_id, Matrix.det_one]
  rw [hzero, mul_zero] at h1
  exact zero_ne_one h1

/-- Reciprocal identity for the Jacobian determinant of a local inverse. -/
theorem jacobianDetOf_local_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x)
    (hinv : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    jacobianDetOf g (f x) = (jacobianDetOf f x)⁻¹ := by
  rw [jacobianDetOf_def, jacobianMat_local_inv hg hf hinv, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', jacobianDetOf_def]

/-- Bridge between `|jacobianDetOf f x|` and Mathlib's `|(fderiv ℝ f x).det|`. -/
theorem abs_jacobianDetOf_eq_abs_det_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    |jacobianDetOf f x| = |(fderiv ℝ f x).det| := by
  rw [jacobianDetOf_eq_fderiv_det]

/-- Change-of-variables formula for Lebesgue integrals on `ι → ℝ` expressed in terms of
`|jacobianDetOf f x|`. -/
theorem lintegral_image_eq_lintegral_abs_jacobianDetOf_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure]
    {f : (ι → ℝ) → (ι → ℝ)} {s : Set (ι → ℝ)}
    (hs : MeasurableSet s) (hf_diff : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf_inj : Set.InjOn f s) (g : (ι → ℝ) → ENNReal) :
    ∫⁻ x in f '' s, g x ∂μ =
      ∫⁻ x in s, ENNReal.ofReal |jacobianDetOf f x| * g (f x) ∂μ := by
  have hf' : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x := fun x hx ↦
    (hf_diff x hx).hasFDerivAt.hasFDerivWithinAt
  simpa [jacobianDetOf_eq_fderiv_det] using
    MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul μ hs hf' hf_inj g

/-- Change-of-variables formula for Bochner integrals on `ι → ℝ` expressed in terms of
`|jacobianDetOf f x|`. -/
theorem integral_image_eq_integral_abs_jacobianDetOf_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (ι → ℝ)} [μ.IsAddHaarMeasure]
    {f : (ι → ℝ) → (ι → ℝ)} {s : Set (ι → ℝ)}
    (hs : MeasurableSet s) (hf_diff : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf_inj : Set.InjOn f s) (g : (ι → ℝ) → F) :
    ∫ x in f '' s, g x ∂μ = ∫ x in s, |jacobianDetOf f x| • g (f x) ∂μ := by
  have hf' : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x := fun x hx ↦
    (hf_diff x hx).hasFDerivAt.hasFDerivWithinAt
  simpa [jacobianDetOf_eq_fderiv_det] using
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul μ hs hf' hf_inj g

end JacobianPi

section JacobianEuclidean

/-- Explicit Jacobian matrix of a map `f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` at `x`,
with `(i, j)` entry equal to the `i`-th coordinate of `fderiv ℝ f x (EuclideanSpace.single j 1)`. -/
noncomputable def euclideanJacobianMat {ι κ : Type*} [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) : Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ f x (EuclideanSpace.single j 1) i

theorem euclideanJacobianMat_def {ι κ : Type*} [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    euclideanJacobianMat f x = Matrix.of fun i j ↦ fderiv ℝ f x (EuclideanSpace.single j 1) i := by
  unfold euclideanJacobianMat
  rfl

@[simp, grind =]
theorem euclideanJacobianMat_apply {ι κ : Type*} [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) (i : κ) (j : ι) :
    euclideanJacobianMat f x i j = fderiv ℝ f x (EuclideanSpace.single j 1) i := by
  rw [euclideanJacobianMat_def, Matrix.of_apply]

/-- Bridge identifying `euclideanJacobianMat f x` with `jacobianMat` of the coordinate
representation `y ↦ (f (WithLp.toLp 2 y)).ofLp` on `ι → ℝ`. -/
theorem euclideanJacobianMat_eq_jacobianMat {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x : EuclideanSpace ℝ ι) :
    euclideanJacobianMat f x =
      jacobianMat (fun y : ι → ℝ ↦ (f (WithLp.toLp 2 y)).ofLp) x.ofLp := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  let e₁ : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  let e₂ : EuclideanSpace ℝ κ ≃L[ℝ] (κ → ℝ) := EuclideanSpace.equiv κ ℝ
  have hfun : (fun y : ι → ℝ ↦ (f (WithLp.toLp 2 y)).ofLp) = e₂ ∘ (f ∘ e₁.symm) := rfl
  have hcomp :
      fderiv ℝ (fun y : ι → ℝ ↦ (f (WithLp.toLp 2 y)).ofLp) x.ofLp =
        e₂.toContinuousLinearMap.comp
          ((fderiv ℝ f x).comp e₁.symm.toContinuousLinearMap) := by
    rw [hfun, e₂.comp_fderiv, fderiv_comp_cle_right e₁.symm f x.ofLp]
    rfl
  ext i j
  rw [euclideanJacobianMat_apply, jacobianMat_apply, hcomp]
  have hsingle : e₁.symm (Pi.single j (1 : ℝ)) = EuclideanSpace.single j (1 : ℝ) :=
    toLp_pi_single j
  simp [e₂, hsingle]

/-- Matrix-vector multiplication by `euclideanJacobianMat f x` computes the coordinates of
`fderiv ℝ f x v`. -/
@[simp]
theorem euclideanJacobianMat_mulVec {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (x v : EuclideanSpace ℝ ι) :
    euclideanJacobianMat f x *ᵥ v.ofLp = (fderiv ℝ f x v).ofLp := by
  have : Fintype κ := Fintype.ofFinite κ
  rw [euclideanJacobianMat_eq_jacobianMat, jacobianMat_mulVec]
  let e₁ : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  let e₂ : EuclideanSpace ℝ κ ≃L[ℝ] (κ → ℝ) := EuclideanSpace.equiv κ ℝ
  have hfun : (fun y : ι → ℝ ↦ (f (WithLp.toLp 2 y)).ofLp) = e₂ ∘ (f ∘ e₁.symm) := rfl
  rw [hfun, e₂.comp_fderiv, fderiv_comp_cle_right e₁.symm f x.ofLp]
  rfl

/-- Coordinate directional-derivative formula for the entries of `euclideanJacobianMat f x`. -/
theorem euclideanJacobianMat_entry_eq_deriv {ι κ : Type*} [Finite ι] [Finite κ] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι}
    (hf : DifferentiableAt ℝ f x) (i : κ) (j : ι) :
    euclideanJacobianMat f x i j =
      deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1) i) 0 := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype κ := Fintype.ofFinite κ
  have hray : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) 0 := by
    simpa using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single j 1) := by
    simpa using hf.hasFDerivAt
  have hcomp := hf0.comp_hasDerivAt 0 hray
  have hcoord : HasDerivAt (fun t : ℝ ↦ f (x + t • EuclideanSpace.single j 1) i)
      (fderiv ℝ f x (EuclideanSpace.single j 1) i) 0 := by
    simpa [Function.comp_def] using
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hcomp
  rw [euclideanJacobianMat_apply, hcoord.deriv]

/-- The Euclidean Jacobian matrix of the identity map is `1`. -/
@[simp]
theorem euclideanJacobianMat_id {ι : Type*} [Finite ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    euclideanJacobianMat (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x = 1 := by
  rw [euclideanJacobianMat_eq_jacobianMat]
  exact jacobianMat_id x.ofLp

/-- Matrix chain rule for `euclideanJacobianMat`. -/
theorem euclideanJacobianMat_comp {ι κ μ : Type*} [Finite ι] [Fintype κ] [Finite μ]
    [DecidableEq ι] [DecidableEq κ]
    {g : EuclideanSpace ℝ κ → EuclideanSpace ℝ μ}
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {x : EuclideanSpace ℝ ι}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    euclideanJacobianMat (g ∘ f) x =
      euclideanJacobianMat g (f x) * euclideanJacobianMat f x := by
  have : Fintype ι := Fintype.ofFinite ι
  have : Fintype μ := Fintype.ofFinite μ
  let e₁ : EuclideanSpace ℝ ι ≃L[ℝ] (ι → ℝ) := EuclideanSpace.equiv ι ℝ
  let e₂ : EuclideanSpace ℝ κ ≃L[ℝ] (κ → ℝ) := EuclideanSpace.equiv κ ℝ
  let e₃ : EuclideanSpace ℝ μ ≃L[ℝ] (μ → ℝ) := EuclideanSpace.equiv μ ℝ
  rw [euclideanJacobianMat_eq_jacobianMat, euclideanJacobianMat_eq_jacobianMat,
    euclideanJacobianMat_eq_jacobianMat]
  have hg' : DifferentiableAt ℝ (fun z : κ → ℝ ↦ (g (WithLp.toLp 2 z)).ofLp) (f x).ofLp := by
    have h1 : DifferentiableAt ℝ (g ∘ e₂.symm) (f x).ofLp :=
      hg.comp (f x).ofLp e₂.symm.differentiableAt
    exact e₃.differentiableAt.comp (f x).ofLp h1
  have hf' : DifferentiableAt ℝ (fun y : ι → ℝ ↦ (f (WithLp.toLp 2 y)).ofLp) x.ofLp := by
    have h1 : DifferentiableAt ℝ (f ∘ e₁.symm) x.ofLp :=
      hf.comp x.ofLp e₁.symm.differentiableAt
    exact e₂.differentiableAt.comp x.ofLp h1
  exact jacobianMat_comp hg' hf'

/-- Inverse-function matrix identity on `EuclideanSpace ℝ ι`. -/
theorem euclideanJacobianMat_local_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x)
    (hinv : ∀ᶠ y in 𝓝 x, g (f y) = y) :
    euclideanJacobianMat g (f x) = (euclideanJacobianMat f x)⁻¹ := by
  have hmul : euclideanJacobianMat g (f x) * euclideanJacobianMat f x = 1 := by
    rw [← euclideanJacobianMat_comp hg hf]
    have hEq : (g ∘ f) =ᶠ[𝓝 x] id := hinv
    have hcongr : fderiv ℝ (g ∘ f) x = fderiv ℝ id x := hEq.fderiv_eq
    ext i j
    simp [euclideanJacobianMat_apply, hcongr, PiLp.single_apply, Matrix.one_apply]
  exact (Matrix.inv_eq_left_inv hmul).symm

/-- Explicit Jacobian determinant of `f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι` at `x`. -/
noncomputable def euclideanJacobianDetOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) : ℝ :=
  (euclideanJacobianMat f x).det

theorem euclideanJacobianDetOf_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    euclideanJacobianDetOf f x = (euclideanJacobianMat f x).det := by
  unfold euclideanJacobianDetOf
  rfl

/-- Bridge identifying `euclideanJacobianDetOf` with `jacobianDetOf` on `ι → ℝ`. -/
theorem euclideanJacobianDetOf_eq_jacobianDetOf {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    euclideanJacobianDetOf f x =
      jacobianDetOf (fun y : ι → ℝ ↦ (f (WithLp.toLp 2 y)).ofLp) x.ofLp := by
  rw [euclideanJacobianDetOf_def, jacobianDetOf_def, euclideanJacobianMat_eq_jacobianMat]

/-- `euclideanJacobianDetOf f x` equals the coordinate-free determinant `(fderiv ℝ f x).det`. -/
theorem euclideanJacobianDetOf_eq_fderiv_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    euclideanJacobianDetOf f x = (fderiv ℝ f x).det := by
  rw [euclideanJacobianDetOf_def]
  have hmat : euclideanJacobianMat f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis
        (EuclideanSpace.basisFun ι ℝ).toBasis (fderiv ℝ f x).toLinearMap := by
    ext i j
    simp [LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  rw [hmat]
  exact LinearMap.det_toMatrix (EuclideanSpace.basisFun ι ℝ).toBasis (fderiv ℝ f x).toLinearMap

/-- Multiplicativity of `euclideanJacobianDetOf` under composition. -/
theorem euclideanJacobianDetOf_comp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {x : EuclideanSpace ℝ ι}
    (hg : DifferentiableAt ℝ g (f x)) (hf : DifferentiableAt ℝ f x) :
    euclideanJacobianDetOf (g ∘ f) x =
      euclideanJacobianDetOf g (f x) * euclideanJacobianDetOf f x := by
  rw [euclideanJacobianDetOf_def, euclideanJacobianMat_comp hg hf, Matrix.det_mul,
    ← euclideanJacobianDetOf_def, ← euclideanJacobianDetOf_def]

/-- Change-of-variables formula for Bochner integrals on `EuclideanSpace ℝ ι` expressed via
`|euclideanJacobianDetOf f x|`. -/
theorem integral_image_eq_integral_abs_euclideanJacobianDetOf_smul {ι : Type*} [Fintype ι]
    [DecidableEq ι] [MeasurableSpace (EuclideanSpace ℝ ι)] [BorelSpace (EuclideanSpace ℝ ι)]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (EuclideanSpace ℝ ι)} [μ.IsAddHaarMeasure]
    {f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {s : Set (EuclideanSpace ℝ ι)}
    (hs : MeasurableSet s) (hf_diff : ∀ x ∈ s, DifferentiableAt ℝ f x)
    (hf_inj : Set.InjOn f s) (g : EuclideanSpace ℝ ι → F) :
    ∫ x in f '' s, g x ∂μ = ∫ x in s, |euclideanJacobianDetOf f x| • g (f x) ∂μ := by
  have hf' : ∀ x ∈ s, HasFDerivWithinAt f (fderiv ℝ f x) s x := fun x hx ↦
    (hf_diff x hx).hasFDerivAt.hasFDerivWithinAt
  simpa [euclideanJacobianDetOf_eq_fderiv_det] using
    MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul μ hs hf' hf_inj g

end JacobianEuclidean

section HessianPi

/-- Explicit Hessian matrix of a scalar function `f : (ι → ℝ) → ℝ` at `x`, whose `(i, j)` entry
is `iteratedFDeriv ℝ 2 f x ![Pi.single j 1, Pi.single i 1]` (matching the Jacobian matrix of the
coordinate gradient `y ↦ fun i ↦ fderiv ℝ f y (Pi.single i 1)`). -/
noncomputable def hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ iteratedFDeriv ℝ 2 f x ![Pi.single j 1, Pi.single i 1]

theorem hessianMat_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    hessianMat f x =
      Matrix.of fun i j ↦ iteratedFDeriv ℝ 2 f x ![Pi.single j 1, Pi.single i 1] := by
  unfold hessianMat
  rfl

@[simp, grind =]
theorem hessianMat_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (i j : ι) :
    hessianMat f x i j = iteratedFDeriv ℝ 2 f x ![Pi.single j 1, Pi.single i 1] := by
  rw [hessianMat_def, Matrix.of_apply]

/-- Expresses each entry of `hessianMat f x` via nested Fréchet derivatives. -/
theorem hessianMat_apply_eq_fderiv_fderiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) (i j : ι) :
    hessianMat f x i j = fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) := by
  rw [hessianMat_apply, iteratedFDeriv_two_apply]
  rfl

/-- Bilinear-form identity linking matrix-vector action of `hessianMat f x` to `iteratedFDeriv ℝ 2`:
`(hessianMat f x *ᵥ v) ⬝ᵥ w = iteratedFDeriv ℝ 2 f x ![v, w]` holds unconditionally for all
vectors `v, w : ι → ℝ`. -/
theorem hessianMat_mulVec_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x v w : ι → ℝ) :
    (hessianMat f x *ᵥ v) ⬝ᵥ w = iteratedFDeriv ℝ 2 f x ![v, w] := by
  rw [iteratedFDeriv_two_apply]
  have hv : v = ∑ j : ι, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  have hw : w = ∑ i : ι, w i • Pi.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_rhs => rw [hv, hw]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, map_sum, map_smul,
    FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hessianMat_apply_eq_fderiv_fderiv]
  ring

/-- Quadratic-form identity `v ⬝ᵥ (hessianMat f x *ᵥ v) = iteratedFDeriv ℝ 2 f x ![v, v]`. -/
theorem dotProduct_hessianMat_mulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x v : ι → ℝ) :
    v ⬝ᵥ (hessianMat f x *ᵥ v) = iteratedFDeriv ℝ 2 f x ![v, v] := by
  rw [dotProduct_comm, hessianMat_mulVec_dotProduct]

/-- Clairaut–Schwarz symmetry: for a `C²` scalar function `f` at `x`, `hessianMat f x` is
symmetric. -/
theorem isSymm_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMat f x).IsSymm := by
  have hsymm := hf.isSymmSndFDerivAt (by simp)
  ext i j
  rw [Matrix.transpose_apply, hessianMat_apply_eq_fderiv_fderiv,
    hessianMat_apply_eq_fderiv_fderiv]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

/-- For a `C²` real scalar function `f` at `x`, `hessianMat f x` is Hermitian (symmetric). -/
theorem isHermitian_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    (hessianMat f x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_hessianMat hf

/-- For a twice-differentiable function, `hessianMat f x` equals the Jacobian matrix of the
coordinate gradient map `y ↦ fun i ↦ fderiv ℝ f y (Pi.single i 1)`. -/
theorem hessianMat_eq_jacobianMat_coordGrad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    hessianMat f x = jacobianMat (fun y i ↦ fderiv ℝ f y (Pi.single i 1)) x := by
  ext i j
  rw [hessianMat_apply_eq_fderiv_fderiv, jacobianMat_apply]
  let ev : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  have hcoord : ∀ k : ι, DifferentiableAt ℝ (fun y ↦ fderiv ℝ f y (Pi.single k 1)) x := fun k ↦ by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single k (1 : ℝ))).differentiableAt.comp x hf
  rw [fderiv_pi hcoord, ContinuousLinearMap.pi_apply]
  have hfun : (fun y ↦ fderiv ℝ f y (Pi.single i 1)) = ev ∘ fderiv ℝ f := rfl
  rw [hfun, fderiv_comp x ev.differentiableAt hf, ev.fderiv]
  rfl

/-- Local congruence for the Hessian matrix. -/
theorem hessianMat_congr_eventuallyEq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → ℝ} {x : ι → ℝ} (h : f =ᶠ[𝓝 x] g) :
    hessianMat f x = hessianMat g x := by
  ext i j
  rw [hessianMat_apply_eq_fderiv_fderiv, hessianMat_apply_eq_fderiv_fderiv,
    h.fderiv.fderiv_eq]

/-- The Hessian matrix of a constant function is zero. -/
@[simp]
theorem hessianMat_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) (x : ι → ℝ) :
    hessianMat (fun _ : ι → ℝ ↦ c) x = 0 := by
  ext i j
  rw [hessianMat_apply_eq_fderiv_fderiv]
  simp

/-- The Hessian matrix of an affine function `y ↦ b ⬝ᵥ y + c` is zero. -/
theorem hessianMat_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (c : ℝ) (x : ι → ℝ) :
    hessianMat (fun y : ι → ℝ ↦ b ⬝ᵥ y + c) x = 0 := by
  let Llin : (ι → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂' ℝ ℝ (fun u v : ι → ℝ ↦ u ⬝ᵥ v)
      (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
      (fun _ _ _ ↦ dotProduct_add _ _ _) (fun _ _ _ ↦ dotProduct_smul _ _ _) b
  let L : (ι → ℝ) →L[ℝ] ℝ := Llin.toContinuousLinearMap
  have hfd : fderiv ℝ (fun y : ι → ℝ ↦ b ⬝ᵥ y + c) = fun _ ↦ L := by
    ext y v
    have hL : HasFDerivAt (fun y : ι → ℝ ↦ b ⬝ᵥ y + c) L y := by
      simpa [L, Llin] using L.hasFDerivAt.add_const c
    rw [hL.fderiv]
  ext i j
  rw [hessianMat_apply_eq_fderiv_fderiv, hfd]
  simp

/-- Additivity of the Hessian matrix for `C²` scalar functions. -/
theorem hessianMat_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    hessianMat (fun y ↦ f y + g y) x = hessianMat f x + hessianMat g x := by
  have h1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have h2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hsum : fderiv ℝ (fun y ↦ f y + g y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y + fderiv ℝ g y := by
    filter_upwards [h1, h2] with y hyf hyg
    exact fderiv_fun_add hyf hyg
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  ext i j
  rw [Matrix.add_apply, hessianMat_apply_eq_fderiv_fderiv,
    hessianMat_apply_eq_fderiv_fderiv, hessianMat_apply_eq_fderiv_fderiv,
    hsum.fderiv_eq, fderiv_fun_add hf' hg']
  simp

/-- Subtraction rule for the Hessian matrix of `C²` scalar functions. -/
theorem hessianMat_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    hessianMat (fun y ↦ f y - g y) x = hessianMat f x - hessianMat g x := by
  have h1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have h2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hsub : fderiv ℝ (fun y ↦ f y - g y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y - fderiv ℝ g y := by
    filter_upwards [h1, h2] with y hyf hyg
    exact fderiv_fun_sub hyf hyg
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  ext i j
  rw [Matrix.sub_apply, hessianMat_apply_eq_fderiv_fderiv,
    hessianMat_apply_eq_fderiv_fderiv, hessianMat_apply_eq_fderiv_fderiv,
    hsub.fderiv_eq, fderiv_fun_sub hf' hg']
  simp

/-- Negation rule for the Hessian matrix. -/
theorem hessianMat_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    hessianMat (fun y ↦ -f y) x = -hessianMat f x := by
  have hneg : fderiv ℝ (fun y ↦ -f y) = fun y ↦ -fderiv ℝ f y := by
    ext y v
    simp [fderiv_fun_neg]
  ext i j
  rw [Matrix.neg_apply, hessianMat_apply_eq_fderiv_fderiv,
    hessianMat_apply_eq_fderiv_fderiv, hneg]
  simp [fderiv_fun_neg]

/-- Scalar multiplication rule for the Hessian matrix. -/
theorem hessianMat_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : (ι → ℝ) → ℝ) (x : ι → ℝ) :
    hessianMat (fun y ↦ c * f y) x = c • hessianMat f x := by
  have hsmul : fderiv ℝ (fun y ↦ c * f y) = fun y ↦ c • fderiv ℝ f y := by
    have hfun : (fun y ↦ c * f y) = c • f := by
      ext y
      simp [smul_eq_mul]
    rw [hfun, fderiv_const_smul_field c]
    rfl
  ext i j
  rw [Matrix.smul_apply, smul_eq_mul, hessianMat_apply_eq_fderiv_fderiv,
    hessianMat_apply_eq_fderiv_fderiv, hsmul]
  have h2 : fderiv ℝ (fun y ↦ c • fderiv ℝ f y) x = c • fderiv ℝ (fderiv ℝ f) x :=
    congrFun (fderiv_const_smul_field c) x
  simp [h2]

/-- Explicit Hessian of a quadratic form `y ↦ y ⬝ᵥ (A *ᵥ y)` is `A + Aᵀ`. -/
theorem hessianMat_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) :
    hessianMat (fun y : ι → ℝ ↦ y ⬝ᵥ (A *ᵥ y)) x = A + Aᵀ := by
  let Blin : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) →ₗ[ℝ] ℝ :=
    LinearMap.mk₂' ℝ ℝ (fun u v : ι → ℝ ↦ u ⬝ᵥ (A *ᵥ v))
      (fun _ _ _ ↦ add_dotProduct _ _ _) (fun _ _ _ ↦ smul_dotProduct _ _ _)
      (fun _ _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add])
      (fun _ _ _ ↦ by simp [Matrix.mulVec_smul, dotProduct_smul])
  let B₁ : (ι → ℝ) →ₗ[ℝ] ((ι → ℝ) →L[ℝ] ℝ) :=
    { toFun := fun u ↦ (Blin u).toContinuousLinearMap
      map_add' := fun u₁ u₂ ↦ by
        ext v
        change Blin (u₁ + u₂) v = Blin u₁ v + Blin u₂ v
        simp [map_add]
      map_smul' := fun r u ↦ by
        ext v
        change Blin (r • u) v = r • Blin u v
        simp [map_smul] }
  let B : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ := B₁.toContinuousLinearMap
  have hB_apply : ∀ u v : ι → ℝ, B u v = u ⬝ᵥ (A *ᵥ v) := fun u v ↦ rfl
  have hfd : fderiv ℝ (fun y : ι → ℝ ↦ y ⬝ᵥ (A *ᵥ y)) =
      fun y ↦ B y + B.flip y := by
    ext y v
    have hpair : HasFDerivAt (fun z : ι → ℝ ↦ (z, z))
        ((ContinuousLinearMap.id ℝ (ι → ℝ)).prod (ContinuousLinearMap.id ℝ (ι → ℝ))) y :=
      (hasFDerivAt_id y).prodMk (hasFDerivAt_id y)
    have hdiag :=
      (B.isBoundedBilinearMap.hasFDerivAt (y, y)).comp (f := fun z : ι → ℝ ↦ (z, z)) y hpair
    have hfun :
        (fun z : ι → ℝ ↦ z ⬝ᵥ (A *ᵥ z)) =
          (fun p : (ι → ℝ) × (ι → ℝ) ↦ B p.1 p.2) ∘ fun z ↦ (z, z) := by
      ext z
      exact (hB_apply z z).symm
    rw [hfun, hdiag.fderiv]
    simp [IsBoundedBilinearMap.deriv_apply]
  have hfd2 : HasFDerivAt (fun y : ι → ℝ ↦ B y + B.flip y) (B + B.flip) x :=
    B.hasFDerivAt.add B.flip.hasFDerivAt
  ext i j
  rw [hessianMat_apply_eq_fderiv_fderiv, hfd, hfd2.fderiv]
  simp only [add_apply, ContinuousLinearMap.flip_apply, hB_apply, Matrix.add_apply,
    Matrix.transpose_apply, Matrix.mulVec_single_one, single_dotProduct, one_mul,
    Matrix.col_apply, add_comm]

/-- Explicit Hessian of `(1 / 2) * (y ⬝ᵥ (A *ᵥ y))` for a symmetric matrix `A` is `A`. -/
theorem hessianMat_half_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsSymm) (x : ι → ℝ) :
    hessianMat (fun y : ι → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (A *ᵥ y))) x = A := by
  rw [hessianMat_smul, hessianMat_quadForm, hA.eq]
  ext i j
  simp
  ring

/-- Affine precomposition rule for the Hessian matrix:
`hessianMat (fun y ↦ f (A *ᵥ y + b)) x = Aᵀ * hessianMat f (A *ᵥ x + b) * A`. -/
theorem hessianMat_comp_affine {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {f : (κ → ℝ) → ℝ} (A : Matrix κ ι ℝ) (b : κ → ℝ) {x : ι → ℝ}
    (hf : ContDiffAt ℝ 2 f (A *ᵥ x + b)) :
    hessianMat (fun y : ι → ℝ ↦ f (A *ᵥ y + b)) x =
      Aᵀ * hessianMat f (A *ᵥ x + b) * A := by
  let L : (ι → ℝ) →L[ℝ] (κ → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
  let φ : (ι → ℝ) → (κ → ℝ) := fun y ↦ L y + b
  have hφ_eq : ∀ y, φ y = A *ᵥ y + b := fun y ↦ by simp [φ, L]
  have hφ_fd : ∀ y, HasFDerivAt φ L y := fun y ↦ L.hasFDerivAt.add_const b
  have hφ_cont : Continuous φ := L.continuous.add continuous_const
  have hf_ev : ∀ᶠ z in 𝓝 (φ x), DifferentiableAt ℝ f z := by
    rw [hφ_eq x]
    exact (hf.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
  have hfd_comp :
      fderiv ℝ (f ∘ φ) =ᶠ[𝓝 x] fun y ↦ (fderiv ℝ f (φ y)).comp L := by
    have hpre : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (φ y) :=
      hφ_cont.continuousAt.eventually hf_ev
    filter_upwards [hpre] with y hy
    exact (hy.hasFDerivAt.comp y (hφ_fd y)).fderiv
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) (φ x) := by
    rw [hφ_eq x]
    exact (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  let post : ((κ → ℝ) →L[ℝ] ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (ι → ℝ) (κ → ℝ) ℝ).flip L
  have hpost_fd :
      HasFDerivAt (fun y ↦ post (fderiv ℝ f (φ y)))
        (post.comp ((fderiv ℝ (fderiv ℝ f) (φ x)).comp L)) x :=
    post.hasFDerivAt.comp x (hf'.hasFDerivAt.comp x (hφ_fd x))
  have hfd2 :
      fderiv ℝ (fderiv ℝ (f ∘ φ)) x = post.comp ((fderiv ℝ (fderiv ℝ f) (φ x)).comp L) := by
    rw [hfd_comp.fderiv_eq]
    exact hpost_fd.fderiv
  ext i j
  have hfun : (fun y : ι → ℝ ↦ f (A *ᵥ y + b)) = f ∘ φ := by
    ext y
    simp [hφ_eq]
  rw [hfun, hessianMat_apply_eq_fderiv_fderiv, hfd2]
  have hLi : L (Pi.single i 1) = A *ᵥ Pi.single i 1 := by simp [L]
  have hLj : L (Pi.single j 1) = A *ᵥ Pi.single j 1 := by simp [L]
  have heval :
      (post.comp ((fderiv ℝ (fderiv ℝ f) (φ x)).comp L)) (Pi.single j 1) (Pi.single i 1) =
        iteratedFDeriv ℝ 2 f (φ x) ![L (Pi.single j 1), L (Pi.single i 1)] := by
    rw [iteratedFDeriv_two_apply]
    rfl
  rw [heval, ← hessianMat_mulVec_dotProduct, hφ_eq x, hLi, hLj]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
    Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- General `C²` Hessian chain rule for scalar composition `f ∘ g`:
`hessianMat (f ∘ g) x = (jacobianMat g x)ᵀ * hessianMat f (g x) * jacobianMat g x +
  ∑ k, (fderiv ℝ f (g x) (Pi.single k 1)) • hessianMat (fun y ↦ g y k) x`. -/
theorem hessianMat_comp {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {f : (κ → ℝ) → ℝ} {g : (ι → ℝ) → (κ → ℝ)} {x : ι → ℝ}
    (hf : ContDiffAt ℝ 2 f (g x)) (hg : ContDiffAt ℝ 2 g x) :
    hessianMat (f ∘ g) x =
      (jacobianMat g x)ᵀ * hessianMat f (g x) * jacobianMat g x +
        ∑ k : κ, (fderiv ℝ f (g x) (Pi.single k 1)) • hessianMat (fun y ↦ g y k) x := by
  have hg_cont : ContinuousAt g x := hg.continuousAt
  have hf_ev : ∀ᶠ z in 𝓝 (g x), DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
  have hg_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt (by simp)
  have hfd_comp :
      fderiv ℝ (f ∘ g) =ᶠ[𝓝 x] fun y ↦ (fderiv ℝ f (g y)).comp (fderiv ℝ g y) := by
    filter_upwards [hg_cont.eventually hf_ev, hg_ev] with y hyf hyg
    exact fderiv_comp y hyf hyg
  have hf' : DifferentiableAt ℝ (fderiv ℝ f) (g x) :=
    (hf.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hg' : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
  have hg_diff : DifferentiableAt ℝ g x := hg.differentiableAt (by simp)
  let compB : ((κ → ℝ) →L[ℝ] ℝ) →L[ℝ] ((ι → ℝ) →L[ℝ] (κ → ℝ)) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ (ι → ℝ) (κ → ℝ) ℝ
  have h1 : HasFDerivAt (fun y ↦ fderiv ℝ f (g y))
      ((fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x)) x :=
    hf'.hasFDerivAt.comp x hg_diff.hasFDerivAt
  have hprod :
      HasFDerivAt (fun y ↦ compB (fderiv ℝ f (g y)) (fderiv ℝ g y))
        ((compB.isBoundedBilinearMap.deriv (fderiv ℝ f (g x), fderiv ℝ g x)).comp
          (((fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x)).prod (fderiv ℝ (fderiv ℝ g) x)))
        x := by
    simpa [Function.comp_def] using
      (compB.isBoundedBilinearMap.hasFDerivAt (fderiv ℝ f (g x), fderiv ℝ g x)).comp x
        (h1.prodMk hg'.hasFDerivAt)
  have hfd2 :
      fderiv ℝ (fderiv ℝ (f ∘ g)) x =
        (compB.isBoundedBilinearMap.deriv (fderiv ℝ f (g x), fderiv ℝ g x)).comp
          (((fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x)).prod (fderiv ℝ (fderiv ℝ g) x)) := by
    rw [hfd_comp.fderiv_eq]
    exact hprod.fderiv
  ext i j
  rw [hessianMat_apply_eq_fderiv_fderiv, hfd2, Matrix.add_apply, Matrix.sum_apply]
  have hsplit :
      ((compB.isBoundedBilinearMap.deriv (fderiv ℝ f (g x), fderiv ℝ g x)).comp
          (((fderiv ℝ (fderiv ℝ f) (g x)).comp (fderiv ℝ g x)).prod (fderiv ℝ (fderiv ℝ g) x)))
          (Pi.single j 1) (Pi.single i 1) =
        fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x (Pi.single j 1)) (fderiv ℝ g x (Pi.single i 1)) +
          fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single i 1)) := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, compB, add_apply, ContinuousLinearMap.compL_apply]
    ring
  rw [hsplit]
  have hterm1 :
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x (Pi.single j 1)) (fderiv ℝ g x (Pi.single i 1)) =
        ((jacobianMat g x)ᵀ * hessianMat f (g x) * jacobianMat g x) i j := by
    have hev :
        fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x (Pi.single j 1)) (fderiv ℝ g x (Pi.single i 1)) =
          iteratedFDeriv ℝ 2 f (g x)
            ![fderiv ℝ g x (Pi.single j 1), fderiv ℝ g x (Pi.single i 1)] := by
      rw [iteratedFDeriv_two_apply]
      rfl
    rw [hev, ← hessianMat_mulVec_dotProduct]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      jacobianMat_apply]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hterm2 :
      fderiv ℝ f (g x) (fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single i 1)) =
        ∑ k : κ, ((fderiv ℝ f (g x) (Pi.single k 1)) • hessianMat (fun y ↦ g y k) x) i j := by
    have hv :
        fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single i 1) =
          ∑ k : κ, (fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single i 1) k) •
            Pi.single k (1 : ℝ) := by
      ext m
      simp [Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.smul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_eq :
        fderiv ℝ (fderiv ℝ g) x (Pi.single j 1) (Pi.single i 1) k =
          hessianMat (fun y ↦ g y k) x i j := by
      let pk : (κ → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) k
      let postk : ((ι → ℝ) →L[ℝ] (κ → ℝ)) →L[ℝ] ((ι → ℝ) →L[ℝ] ℝ) :=
        ContinuousLinearMap.compL ℝ (ι → ℝ) (κ → ℝ) ℝ pk
      have hgk : fderiv ℝ (fun y ↦ g y k) =ᶠ[𝓝 x] fun y ↦ postk (fderiv ℝ g y) := by
        filter_upwards [hg_ev] with y hy
        exact (pk.hasFDerivAt.comp y hy.hasFDerivAt).fderiv
      have hpostk : HasFDerivAt (fun y ↦ postk (fderiv ℝ g y))
          (postk.comp (fderiv ℝ (fderiv ℝ g) x)) x := by
        simpa [Function.comp_def] using postk.hasFDerivAt.comp x hg'.hasFDerivAt
      rw [hessianMat_apply_eq_fderiv_fderiv, hgk.fderiv_eq, hpostk.fderiv]
      rfl
    rw [hk_eq, mul_comm]
  rw [hterm1, hterm2]

/-- Continuity of `x ↦ hessianMat f x` at any point where `f` is `C²`. -/
theorem continuousAt_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (hessianMat f) x := by
  have h2 : ContinuousAt (iteratedFDeriv ℝ 2 f) x := hf.continuousAt_iteratedFDeriv (by simp)
  change ContinuousAt (fun y i j ↦ hessianMat f y i j) x
  rw [continuousAt_pi]
  intro i
  rw [continuousAt_pi]
  intro j
  have hev : Continuous (fun T : (ι → ℝ) [×2]→L[ℝ] ℝ ↦ T ![Pi.single j 1, Pi.single i 1]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ ι → ℝ) ℝ
      ![Pi.single j 1, Pi.single i 1]).continuous
  simpa [Function.comp_def, hessianMat_apply] using hev.continuousAt.comp h2

end HessianPi

section HessianEuclidean

/-- Explicit Hessian matrix of `f : EuclideanSpace ℝ ι → ℝ` at `x`, whose `(i, j)` entry is
`iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1, EuclideanSpace.single i 1]`. -/
noncomputable def euclideanHessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1, EuclideanSpace.single i 1]

theorem euclideanHessianMat_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanHessianMat f x =
      Matrix.of fun i j ↦
        iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] := by
  unfold euclideanHessianMat
  rfl

@[simp, grind =]
theorem euclideanHessianMat_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) (i j : ι) :
    euclideanHessianMat f x i j =
      iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single j 1, EuclideanSpace.single i 1] := by
  rw [euclideanHessianMat_def, Matrix.of_apply]

/-- Bridge identifying `euclideanHessianMat f x` with `hessianMat` of the coordinate pull-back
`y ↦ f (WithLp.toLp 2 y)` on `ι → ℝ`. -/
theorem euclideanHessianMat_eq_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanHessianMat f x = hessianMat (fun y : ι → ℝ ↦ f (WithLp.toLp 2 y)) x.ofLp := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  ext i j
  rw [euclideanHessianMat_apply, hessianMat_apply, iteratedFDeriv_two_apply,
    iteratedFDeriv_two_apply]
  have hfun : (fun y : ι → ℝ ↦ f (WithLp.toLp 2 y)) = f ∘ e := rfl
  rw [hfun]
  simpa [e, toLp_pi_single] using
    (ContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply e f x.ofLp
      (Pi.single j 1) (Pi.single i 1)).symm

/-- Bilinear-form identity on `EuclideanSpace ℝ ι`:
`(euclideanHessianMat f x *ᵥ v.ofLp) ⬝ᵥ w.ofLp = iteratedFDeriv ℝ 2 f x ![v, w]`. -/
theorem euclideanHessianMat_mulVec_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x v w : EuclideanSpace ℝ ι) :
    (euclideanHessianMat f x *ᵥ v.ofLp) ⬝ᵥ w.ofLp = iteratedFDeriv ℝ 2 f x ![v, w] := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  rw [euclideanHessianMat_eq_hessianMat, hessianMat_mulVec_dotProduct,
    iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  have hfun : (fun y : ι → ℝ ↦ f (WithLp.toLp 2 y)) = f ∘ e := rfl
  rw [hfun]
  simpa [e] using
    ContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply e f x.ofLp v.ofLp w.ofLp

/-- Quadratic-form identity on `EuclideanSpace ℝ ι`. -/
theorem dotProduct_euclideanHessianMat_mulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x v : EuclideanSpace ℝ ι) :
    v.ofLp ⬝ᵥ (euclideanHessianMat f x *ᵥ v.ofLp) = iteratedFDeriv ℝ 2 f x ![v, v] := by
  rw [dotProduct_comm, euclideanHessianMat_mulVec_dotProduct]

/-- Inner-product bilinear-form identity on `EuclideanSpace ℝ ι`. -/
theorem euclideanHessianMat_mulVec_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x v w : EuclideanSpace ℝ ι) :
    ⟪WithLp.toLp 2 (euclideanHessianMat f x *ᵥ v.ofLp), w⟫_ℝ =
      iteratedFDeriv ℝ 2 f x ![v, w] := by
  rw [← euclideanHessianMat_mulVec_dotProduct]
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- Clairaut–Schwarz symmetry for `euclideanHessianMat`. -/
theorem isSymm_euclideanHessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x) :
    (euclideanHessianMat f x).IsSymm := by
  rw [euclideanHessianMat_eq_hessianMat]
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  exact isSymm_hessianMat (hf.comp x.ofLp e.contDiff.contDiffAt)

/-- Hermitian symmetry for `euclideanHessianMat` of a `C²` function. -/
theorem isHermitian_euclideanHessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x) :
    (euclideanHessianMat f x).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact isSymm_euclideanHessianMat hf

/-- For any scalar function on `EuclideanSpace ℝ ι`, `euclideanHessianMat f x` coincides with
the Euclidean Jacobian matrix of Mathlib's `gradient f`. -/
theorem euclideanHessianMat_eq_euclideanJacobianMat_gradient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanHessianMat f x = euclideanJacobianMat (gradient f) x := by
  let D : StrongDual ℝ (EuclideanSpace ℝ ι) ≃L[ℝ] EuclideanSpace ℝ ι :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ ι)).symm.toContinuousLinearEquiv
  have hgrad : gradient f = D ∘ fderiv ℝ f := by
    ext y i
    simp [D, gradient]
  ext i j
  rw [euclideanHessianMat_apply, iteratedFDeriv_two_apply, euclideanJacobianMat_apply,
    hgrad, D.comp_fderiv]
  have hinner :
      (D ((fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single j 1))).ofLp i =
        ⟪D ((fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single j 1)),
          EuclideanSpace.single i 1⟫_ℝ := by
    simp [EuclideanSpace.inner_single_right]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, hinner]
  have hdual :
      ⟪D ((fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single j 1)),
        EuclideanSpace.single i 1⟫_ℝ =
        (fderiv ℝ (fderiv ℝ f) x) (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
    simp [D]
  exact hdual.symm

/-- The Euclidean Hessian matrix of `y ↦ (1 / 2) * ‖y‖ ^ 2` is the identity matrix `1`. -/
theorem euclideanHessianMat_half_norm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    euclideanHessianMat (fun y : EuclideanSpace ℝ ι ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2) x = 1 := by
  rw [euclideanHessianMat_eq_hessianMat]
  have hfun :
      (fun y : ι → ℝ ↦ (1 / 2 : ℝ) * ‖(WithLp.toLp 2 y : EuclideanSpace ℝ ι)‖ ^ 2) =
        fun y : ι → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ y)) := by
    ext y
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  rw [hfun]
  exact hessianMat_half_quadForm Matrix.isSymm_one x.ofLp

/-- Additivity of `euclideanHessianMat` for `C²` functions. -/
theorem euclideanHessianMat_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    euclideanHessianMat (fun y ↦ f y + g y) x =
      euclideanHessianMat f x + euclideanHessianMat g x := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  rw [euclideanHessianMat_eq_hessianMat, euclideanHessianMat_eq_hessianMat,
    euclideanHessianMat_eq_hessianMat]
  exact hessianMat_add (hf.comp x.ofLp e.contDiff.contDiffAt)
    (hg.comp x.ofLp e.contDiff.contDiffAt)

/-- Subtraction rule for `euclideanHessianMat` of `C²` functions. -/
theorem euclideanHessianMat_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f g : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    euclideanHessianMat (fun y ↦ f y - g y) x =
      euclideanHessianMat f x - euclideanHessianMat g x := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  rw [euclideanHessianMat_eq_hessianMat, euclideanHessianMat_eq_hessianMat,
    euclideanHessianMat_eq_hessianMat]
  exact hessianMat_sub (hf.comp x.ofLp e.contDiff.contDiffAt)
    (hg.comp x.ofLp e.contDiff.contDiffAt)

/-- Scalar multiplication rule for `euclideanHessianMat`. -/
theorem euclideanHessianMat_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (f : EuclideanSpace ℝ ι → ℝ) (x : EuclideanSpace ℝ ι) :
    euclideanHessianMat (fun y ↦ c * f y) x = c • euclideanHessianMat f x := by
  rw [euclideanHessianMat_eq_hessianMat, euclideanHessianMat_eq_hessianMat]
  exact hessianMat_smul c (fun y ↦ f (WithLp.toLp 2 y)) x.ofLp

/-- Affine precomposition rule for `euclideanHessianMat`. -/
theorem euclideanHessianMat_comp_affine {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    {f : EuclideanSpace ℝ κ → ℝ} (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f (WithLp.toLp 2 (A *ᵥ x.ofLp) + b)) :
    euclideanHessianMat (fun y : EuclideanSpace ℝ ι ↦ f (WithLp.toLp 2 (A *ᵥ y.ofLp) + b)) x =
      Aᵀ * euclideanHessianMat f (WithLp.toLp 2 (A *ᵥ x.ofLp) + b) * A := by
  let e : (κ → ℝ) ≃L[ℝ] EuclideanSpace ℝ κ := (EuclideanSpace.equiv κ ℝ).symm
  rw [euclideanHessianMat_eq_hessianMat, euclideanHessianMat_eq_hessianMat]
  have hpt : e (A *ᵥ x.ofLp + b.ofLp) = WithLp.toLp 2 (A *ᵥ x.ofLp) + b := by
    ext k
    rfl
  have hf_comp : ContDiffAt ℝ 2 (f ∘ e) (A *ᵥ x.ofLp + b.ofLp) := by
    have hf0 : ContDiffAt ℝ 2 f (e (A *ᵥ x.ofLp + b.ofLp)) := by rwa [hpt]
    exact hf0.comp (A *ᵥ x.ofLp + b.ofLp) e.contDiff.contDiffAt
  have hpt' : (WithLp.toLp 2 (A *ᵥ x.ofLp) + b).ofLp = A *ᵥ x.ofLp + b.ofLp := by
    ext k
    rfl
  have hfun1 :
      (fun y : ι → ℝ ↦ f (WithLp.toLp 2 (A *ᵥ y) + b)) =
        fun y : ι → ℝ ↦ (f ∘ e) (A *ᵥ y + b.ofLp) := by
    ext y
    change f (WithLp.toLp 2 (A *ᵥ y) + b) = f (WithLp.toLp 2 (A *ᵥ y + b.ofLp))
    congr 1
  have hfun2 : (fun z : κ → ℝ ↦ f (WithLp.toLp 2 z)) = f ∘ e := rfl
  rw [hfun1, hfun2, hpt']
  exact hessianMat_comp_affine A b.ofLp hf_comp

/-- Continuity of `x ↦ euclideanHessianMat f x` at any point where `f` is `C²`. -/
theorem continuousAt_euclideanHessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} (hf : ContDiffAt ℝ 2 f x) :
    ContinuousAt (euclideanHessianMat f) x := by
  have h2 : ContinuousAt (iteratedFDeriv ℝ 2 f) x := hf.continuousAt_iteratedFDeriv (by simp)
  change ContinuousAt (fun y i j ↦ euclideanHessianMat f y i j) x
  rw [continuousAt_pi]
  intro i
  rw [continuousAt_pi]
  intro j
  have hev :
      Continuous (fun T : EuclideanSpace ℝ ι [×2]→L[ℝ] ℝ ↦
        T ![EuclideanSpace.single j 1, EuclideanSpace.single i 1]) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ ι) ℝ
      ![EuclideanSpace.single j 1, EuclideanSpace.single i 1]).continuous
  simpa [Function.comp_def, euclideanHessianMat_apply] using hev.continuousAt.comp h2

end HessianEuclidean

section Examples

/-- Concrete non-degenerate nonlinear shear map on `Fin 2 → ℝ` for non-vacuity checks:
`x ↦ (2 * x 0 + (x 1) ^ 2, 3 * x 1)`. -/
def nonlinearShear2D (x : Fin 2 → ℝ) : Fin 2 → ℝ
  | 0 => 2 * x 0 + (x 1) ^ 2
  | 1 => 3 * x 1

/-- Explicit Jacobian matrix of `nonlinearShear2D` at any point `x : Fin 2 → ℝ`. -/
theorem jacobianMat_nonlinearShear2D (x : Fin 2 → ℝ) :
    jacobianMat nonlinearShear2D x =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 2
        | 0, 1 => 2 * x 1
        | 1, 0 => 0
        | 1, 1 => 3 := by
  have hdiff : DifferentiableAt ℝ nonlinearShear2D x := by
    rw [differentiableAt_pi]
    intro i
    fin_cases i
    · change DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ 2 * y 0 + (y 1) ^ 2) x
      exact ((differentiableAt_apply 0 x).const_mul 2).add
        ((differentiableAt_apply 1 x).pow 2)
    · change DifferentiableAt ℝ (fun y : Fin 2 → ℝ ↦ 3 * y 1) x
      exact (differentiableAt_apply 1 x).const_mul 3
  ext i j
  rw [jacobianMat_entry_eq_deriv hdiff]
  fin_cases i <;> fin_cases j <;> simp [nonlinearShear2D, Function.update]

/-- The Jacobian determinant of `nonlinearShear2D` is identically `6` (non-degenerate). -/
theorem jacobianDetOf_nonlinearShear2D (x : Fin 2 → ℝ) :
    jacobianDetOf nonlinearShear2D x = 6 := by
  rw [jacobianDetOf_def, jacobianMat_nonlinearShear2D, Matrix.det_fin_two]
  norm_num

/-- Concrete non-degenerate quadratic benchmark on `Fin 2 → ℝ`:
`f(x) = (x 0) ^ 2 + 2 * x 0 * x 1 + 3 * (x 1) ^ 2` has constant symmetric Hessian
`[[2, 2], [2, 6]]`. -/
theorem hessianMat_example_quadratic (x : Fin 2 → ℝ) :
    hessianMat (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 + 2 * y 0 * y 1 + 3 * (y 1) ^ 2) x =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 2
        | 0, 1 => 2
        | 1, 0 => 2
        | 1, 1 => 6 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 2
      | 0, 1 => 2
      | 1, 0 => 2
      | 1, 1 => 6
  have hA : A.IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hfun :
      (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 + 2 * y 0 * y 1 + 3 * (y 1) ^ 2) =
        fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (A *ᵥ y)) := by
    ext y
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
    ring
  rw [hfun]
  exact hessianMat_half_quadForm hA x

end Examples

end CalculusMatrix
