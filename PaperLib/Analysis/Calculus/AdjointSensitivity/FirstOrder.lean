/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.ImplicitFunction.Basic

/-!
# First-Order Coordinate Adjoint Sensitivity Calculus

This module develops coordinate-space differential calculus, the smooth implicit state chart
construction via `TauCeti.Analysis.Calculus.ImplicitFunctionTheorem`, Newton's state update,
sensitivity matrices, and first-order adjoint gradient and Jacobian-transpose-vector-product
theorems on finite-dimensional real coordinate spaces `(XIdx → ℝ)` and `(UIdx → ℝ)`.

## Main declarations

* `AdjointSensitivity.coordGrad`, `AdjointSensitivity.coordJacobian`: coordinate gradients and
  Jacobians on `(ι → ℝ)`, with Fréchet derivative bridges (`fderiv_eq_dotProduct_coordGrad`,
  `coordJacobian_mulVec`) and matrix chain rule (`coordJacobian_comp`).
* `AdjointSensitivity.partialGradX`, `AdjointSensitivity.partialGradU`,
  `AdjointSensitivity.partialJacX`, `AdjointSensitivity.partialJacU`: state and control partial
  gradients and Jacobians, joint Fréchet derivative decompositions (`fderiv_uncurry_scalar`,
  `fderiv_uncurry_vec`), and composite chain rules (`coordGrad_comp_stateMap`,
  `coordJacobian_comp_stateMap`).
* `AdjointSensitivity.exists_implicitStateMap`, `AdjointSensitivity.ImplicitStateChart`,
  `AdjointSensitivity.ImplicitStateChart.ofRegularZero`: coordinate smooth implicit function
  theorem bridging `ContDiffOn.exists_isOpen_contDiffOn_implicitFunction` and bundled $C^n$
  implicit state charts.
* `AdjointSensitivity.newtonStateStep`, `AdjointSensitivity.newtonStateStep_eq_self_iff`:
  parametric Newton state step and fixed-point characterization of regular zeros.
* `AdjointSensitivity.sensitivityMatrix`, `AdjointSensitivity.coordJacobian_eq_sensitivityMatrix`,
  `AdjointSensitivity.IsForwardTangent`, `AdjointSensitivity.forwardTangent`,
  `AdjointSensitivity.existsUnique_isForwardTangent`: implicit state sensitivity matrix and forward
  tangent equation.
* `AdjointSensitivity.IsFirstOrderAdjoint`, `AdjointSensitivity.firstOrderAdjoint`,
  `AdjointSensitivity.existsUnique_isFirstOrderAdjoint`, `AdjointSensitivity.reducedLagrangian`,
  `AdjointSensitivity.coordGrad_reduced_of_isFirstOrderAdjoint`,
  `AdjointSensitivity.rowGrad_reduced_of_isFirstOrderAdjoint`,
  `AdjointSensitivity.coordJacobian_reduced`,
  `AdjointSensitivity.transpose_coordJacobian_reduced_mulVec`: first-order adjoint system, reduced
  Lagrangian, first-order adjoint gradient theorem (column and $1 \times n_u$ row forms), reduced
  vector Jacobian, and single-adjoint-solve Jacobian-transpose-vector product theorem.
* `AdjointSensitivity.exists_implicitStateChart_fin2`,
  `AdjointSensitivity.exists_isForwardTangent_fin2`,
  `AdjointSensitivity.exists_not_isForwardTangent_fin2`,
  `AdjointSensitivity.exists_isFirstOrderAdjoint_fin2`,
  `AdjointSensitivity.exists_not_isFirstOrderAdjoint_fin2`: non-vacuity and non-tautology witnesses
  on `Fin 2 → ℝ`.

## References

* Thomas Dick, Stephan Schmidt, Nicolas R. Gauger, *Combining Sobolev Smoothing with
  Parameterized Shape Optimization*, arXiv:2109.15279 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AdjointSensitivity

open Filter Set Topology
open scoped ContDiff Matrix

/-! ### 1. Coordinate Gradients and Jacobians -/

section CoordinateCalculus

variable {ι κ μ : Type*}

/-- Coordinate gradient of `φ : (ι → ℝ) → ℝ` at `z`, evaluating `fderiv ℝ φ z` on standard basis
vectors `Pi.single i 1`. -/
noncomputable def coordGrad [DecidableEq ι] (φ : (ι → ℝ) → ℝ) (z : ι → ℝ) : ι → ℝ :=
  fun i ↦ fderiv ℝ φ z (Pi.single i 1)

lemma coordGrad_def [DecidableEq ι] (φ : (ι → ℝ) → ℝ) (z : ι → ℝ) :
    coordGrad φ z = fun i ↦ fderiv ℝ φ z (Pi.single i 1) := rfl

@[simp, grind =] lemma coordGrad_apply [DecidableEq ι] (φ : (ι → ℝ) → ℝ) (z : ι → ℝ) (i : ι) :
    coordGrad φ z i = fderiv ℝ φ z (Pi.single i 1) := rfl

/-- Coordinate Jacobian matrix of `F : (ι → ℝ) → (κ → ℝ)` at `z`. -/
noncomputable def coordJacobian [DecidableEq ι] (F : (ι → ℝ) → (κ → ℝ)) (z : ι → ℝ) :
    Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun z' ↦ F z' i) z (Pi.single j 1)

lemma coordJacobian_def [DecidableEq ι] (F : (ι → ℝ) → (κ → ℝ)) (z : ι → ℝ) :
    coordJacobian F z = Matrix.of fun i j ↦ fderiv ℝ (fun z' ↦ F z' i) z (Pi.single j 1) := rfl

@[simp, grind =] lemma coordJacobian_apply [DecidableEq ι] (F : (ι → ℝ) → (κ → ℝ)) (z : ι → ℝ)
    (i : κ) (j : ι) :
    coordJacobian F z i j = fderiv ℝ (fun z' ↦ F z' i) z (Pi.single j 1) := rfl

lemma coordJacobian_row [DecidableEq ι] (F : (ι → ℝ) → (κ → ℝ)) (z : ι → ℝ) (i : κ) :
    coordJacobian F z i = coordGrad (fun z' ↦ F z' i) z := rfl

theorem coordGrad_congr [DecidableEq ι] {φ ψ : (ι → ℝ) → ℝ} {z : ι → ℝ} (h : φ =ᶠ[𝓝 z] ψ) :
    coordGrad φ z = coordGrad ψ z := by
  ext i; rw [coordGrad_apply, coordGrad_apply, h.fderiv_eq]

@[simp] theorem coordGrad_const [DecidableEq ι] (c : ℝ) (z : ι → ℝ) :
    coordGrad (fun _ : ι → ℝ ↦ c) z = 0 := by
  ext i; simp [coordGrad_apply]

theorem coordGrad_add [Finite ι] [DecidableEq ι] {φ ψ : (ι → ℝ) → ℝ} {z : ι → ℝ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    coordGrad (fun y ↦ φ y + ψ y) z = coordGrad φ z + coordGrad ψ z := by
  cases nonempty_fintype ι
  ext i
  rw [coordGrad_apply, fderiv_fun_add hφ hψ]
  rfl

theorem coordGrad_sub [Finite ι] [DecidableEq ι] {φ ψ : (ι → ℝ) → ℝ} {z : ι → ℝ}
    (hφ : DifferentiableAt ℝ φ z) (hψ : DifferentiableAt ℝ ψ z) :
    coordGrad (fun y ↦ φ y - ψ y) z = coordGrad φ z - coordGrad ψ z := by
  cases nonempty_fintype ι
  ext i
  rw [coordGrad_apply, fderiv_fun_sub hφ hψ]
  rfl

theorem coordGrad_neg [Finite ι] [DecidableEq ι] (φ : (ι → ℝ) → ℝ) (z : ι → ℝ) :
    coordGrad (fun y ↦ -φ y) z = -coordGrad φ z := by
  cases nonempty_fintype ι
  ext i
  rw [coordGrad_apply, fderiv_fun_neg]
  rfl

theorem coordGrad_smul [Finite ι] [DecidableEq ι] {φ : (ι → ℝ) → ℝ} {z : ι → ℝ} (a : ℝ)
    (hφ : DifferentiableAt ℝ φ z) :
    coordGrad (fun y ↦ a • φ y) z = a • coordGrad φ z := by
  cases nonempty_fintype ι
  ext i
  rw [coordGrad_apply]
  change fderiv ℝ (a • φ) z (Pi.single i 1) = (a • coordGrad φ z) i
  rw [(hφ.hasFDerivAt.const_smul a).fderiv]
  rfl

theorem coordGrad_const_mul [Finite ι] [DecidableEq ι] {φ : (ι → ℝ) → ℝ} {z : ι → ℝ} (a : ℝ)
    (hφ : DifferentiableAt ℝ φ z) :
    coordGrad (fun y ↦ a * φ y) z = a • coordGrad φ z :=
  coordGrad_smul a hφ

theorem coordJacobian_congr [DecidableEq ι] {F G : (ι → ℝ) → (κ → ℝ)} {z : ι → ℝ}
    (h : F =ᶠ[𝓝 z] G) :
    coordJacobian F z = coordJacobian G z := by
  ext i j
  have hi : (fun z' ↦ F z' i) =ᶠ[𝓝 z] (fun z' ↦ G z' i) := h.mono fun _ hz ↦ congr_fun hz i
  rw [coordJacobian_apply, coordJacobian_apply, hi.fderiv_eq]

@[simp] theorem coordJacobian_const [DecidableEq ι] (c : κ → ℝ) (z : ι → ℝ) :
    coordJacobian (fun _ : ι → ℝ ↦ c) z = 0 := by
  ext i j; simp [coordJacobian_apply]

/-- Directional Fréchet derivative of a scalar function on `(ι → ℝ)` expressed as the dot product
with its coordinate gradient. -/
theorem fderiv_eq_dotProduct_coordGrad [Fintype ι] [DecidableEq ι] (φ : (ι → ℝ) → ℝ) (z v : ι → ℝ) :
    fderiv ℝ φ z v = coordGrad φ z ⬝ᵥ v := by
  have hv : v = ∑ i : ι, v i • Pi.single (M := fun _ : ι ↦ ℝ) i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp only [map_smul, smul_eq_mul, dotProduct, coordGrad_apply, mul_comm]

/-- Entrywise identification of `coordJacobian F z` with `fderiv ℝ F z` on standard basis
vectors. -/
theorem coordJacobian_apply_eq_fderiv [Finite ι] [Finite κ] [DecidableEq ι]
    {F : (ι → ℝ) → (κ → ℝ)} {z : ι → ℝ} (hF : DifferentiableAt ℝ F z) (i : κ) (j : ι) :
    coordJacobian F z i j = fderiv ℝ F z (Pi.single j 1) i := by
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  have hpi : ∀ k, DifferentiableAt ℝ (fun z' ↦ F z' k) z := fun k ↦ (differentiableAt_pi.mp hF) k
  rw [coordJacobian_apply, fderiv_pi hpi, ContinuousLinearMap.pi_apply]

/-- For a differentiable map `F : (ι → ℝ) → (κ → ℝ)`, multiplying `coordJacobian F z` by `v` yields
`fderiv ℝ F z v`. -/
theorem coordJacobian_mulVec [Fintype ι] [Finite κ] [DecidableEq ι] {F : (ι → ℝ) → (κ → ℝ)}
    {z : ι → ℝ} (hF : DifferentiableAt ℝ F z) (v : ι → ℝ) :
    coordJacobian F z *ᵥ v = fderiv ℝ F z v := by
  cases nonempty_fintype κ
  ext i
  have hpi : ∀ k, DifferentiableAt ℝ (fun z' ↦ F z' k) z := fun k ↦ (differentiableAt_pi.mp hF) k
  rw [Matrix.mulVec, fderiv_pi hpi, ContinuousLinearMap.pi_apply]
  exact (fderiv_eq_dotProduct_coordGrad (fun z' ↦ F z' i) z v).symm

/-- Coordinate matrix chain rule for `G ∘ F`. -/
theorem coordJacobian_comp [Finite ι] [Fintype κ] [Finite μ] [DecidableEq ι] [DecidableEq κ]
    {F : (ι → ℝ) → (κ → ℝ)} {G : (κ → ℝ) → (μ → ℝ)} {z : ι → ℝ}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G (F z)) :
    coordJacobian (G ∘ F) z = coordJacobian G (F z) * coordJacobian F z := by
  cases nonempty_fintype ι
  cases nonempty_fintype μ
  ext i j
  have hcomp : DifferentiableAt ℝ (G ∘ F) z := hG.comp z hF
  have h1 : (coordJacobian (G ∘ F) z *ᵥ Pi.single j 1) i = coordJacobian (G ∘ F) z i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 : ((coordJacobian G (F z) * coordJacobian F z) *ᵥ Pi.single j 1) i =
      (coordJacobian G (F z) * coordJacobian F z) i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← h1, ← h2, ← Matrix.mulVec_mulVec, coordJacobian_mulVec hcomp, coordJacobian_mulVec hF,
    coordJacobian_mulVec hG, fderiv_comp z hG hF, ContinuousLinearMap.comp_apply]

/-- Gradient of a linear scalarization `y ↦ F y ⬝ᵥ v` equals `(coordJacobian F z)ᵀ *ᵥ v`. -/
theorem coordGrad_dotProduct_const [Finite ι] [Fintype κ] [DecidableEq ι]
    {F : (ι → ℝ) → (κ → ℝ)} {z : ι → ℝ} (hF : DifferentiableAt ℝ F z) (v : κ → ℝ) :
    coordGrad (fun y ↦ F y ⬝ᵥ v) z = (coordJacobian F z)ᵀ *ᵥ v := by
  cases nonempty_fintype ι
  have hpi : ∀ k, DifferentiableAt ℝ (fun y ↦ F y k) z := fun k ↦ (differentiableAt_pi.mp hF) k
  have hd : HasFDerivAt (fun y ↦ F y ⬝ᵥ v)
      (∑ k : κ, v k • fderiv ℝ (fun y ↦ F y k) z) z := by
    have hsum : (fun y ↦ F y ⬝ᵥ v) = fun y ↦ ∑ k : κ, v k • F y k := by
      ext y; simp [dotProduct, mul_comm]
    rw [hsum]
    exact HasFDerivAt.fun_sum fun k _ ↦ (hpi k).hasFDerivAt.const_smul (v k)
  ext j
  rw [coordGrad_apply, hd.fderiv, sum_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Matrix.transpose_apply, coordJacobian_apply, mul_comm]

end CoordinateCalculus

/-! ### 2. Partial Gradients, Partial Jacobians, and Joint Chain Rules -/

section PartialCalculus

variable {XIdx UIdx RIdx : Type*}

/-- State partial gradient `∇_x φ(x, u)` of a bivariate scalar function. -/
noncomputable def partialGradX [DecidableEq XIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) : XIdx → ℝ :=
  coordGrad (fun x' ↦ φ x' u) x

lemma partialGradX_def [DecidableEq XIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    partialGradX φ x u = coordGrad (fun x' ↦ φ x' u) x := rfl

@[simp, grind =] lemma partialGradX_apply [DecidableEq XIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) (i : XIdx) :
    partialGradX φ x u i = fderiv ℝ (fun x' ↦ φ x' u) x (Pi.single i 1) := rfl

/-- Control partial gradient `∇_u φ(x, u)` of a bivariate scalar function. -/
noncomputable def partialGradU [DecidableEq UIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) : UIdx → ℝ :=
  coordGrad (fun u' ↦ φ x u') u

lemma partialGradU_def [DecidableEq UIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    partialGradU φ x u = coordGrad (fun u' ↦ φ x u') u := rfl

@[simp, grind =] lemma partialGradU_apply [DecidableEq UIdx]
    (φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (x : XIdx → ℝ) (u : UIdx → ℝ) (j : UIdx) :
    partialGradU φ x u j = fderiv ℝ (fun u' ↦ φ x u') u (Pi.single j 1) := rfl

/-- State partial Jacobian `∇_x r(x, u)` of a bivariate vector-valued map. -/
noncomputable def partialJacX [DecidableEq XIdx]
    (r : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    Matrix RIdx XIdx ℝ :=
  coordJacobian (fun x' ↦ r x' u) x

lemma partialJacX_def [DecidableEq XIdx]
    (r : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    partialJacX r x u = coordJacobian (fun x' ↦ r x' u) x := rfl

@[simp, grind =] lemma partialJacX_apply [DecidableEq XIdx]
    (r : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ)
    (i : RIdx) (j : XIdx) :
    partialJacX r x u i j = fderiv ℝ (fun x' ↦ r x' u i) x (Pi.single j 1) := rfl

/-- Control partial Jacobian `∇_u r(x, u)` of a bivariate vector-valued map. -/
noncomputable def partialJacU [DecidableEq UIdx]
    (r : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    Matrix RIdx UIdx ℝ :=
  coordJacobian (fun u' ↦ r x u') u

lemma partialJacU_def [DecidableEq UIdx]
    (r : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    partialJacU r x u = coordJacobian (fun u' ↦ r x u') u := rfl

@[simp, grind =] lemma partialJacU_apply [DecidableEq UIdx]
    (r : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ)
    (i : RIdx) (j : UIdx) :
    partialJacU r x u i j = fderiv ℝ (fun u' ↦ r x u' i) u (Pi.single j 1) := rfl

private lemma hasFDerivAt_sliceX {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × E₂ → F} {x : E₁} {u : E₂} (hf : DifferentiableAt ℝ f (x, u)) :
    HasFDerivAt (fun x' ↦ f (x', u))
      ((fderiv ℝ f (x, u)).comp (ContinuousLinearMap.inl ℝ E₁ E₂)) x :=
  HasFDerivAt.comp (g := f) (f := fun x' ↦ (x', u)) x hf.hasFDerivAt
    ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x))

private lemma hasFDerivAt_sliceU {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E₁ × E₂ → F} {x : E₁} {u : E₂} (hf : DifferentiableAt ℝ f (x, u)) :
    HasFDerivAt (fun u' ↦ f (x, u'))
      ((fderiv ℝ f (x, u)).comp (ContinuousLinearMap.inr ℝ E₁ E₂)) u :=
  HasFDerivAt.comp (g := f) (f := fun u' ↦ (x, u')) u hf.hasFDerivAt
    ((hasFDerivAt_const x u).prodMk (hasFDerivAt_id u))

/-- Joint Fréchet derivative decomposition of a differentiable scalar function `φ(x, u)`. -/
theorem fderiv_uncurry_scalar [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (x, u)) (dx : XIdx → ℝ) (du : UIdx → ℝ) :
    fderiv ℝ (Function.uncurry φ) (x, u) (dx, du) =
      partialGradX φ x u ⬝ᵥ dx + partialGradU φ x u ⬝ᵥ du := by
  have hx : HasFDerivAt (fun x' ↦ φ x' u)
      ((fderiv ℝ (Function.uncurry φ) (x, u)).comp (.inl ℝ _ _)) x := hasFDerivAt_sliceX hφ
  have hu : HasFDerivAt (fun u' ↦ φ x u')
      ((fderiv ℝ (Function.uncurry φ) (x, u)).comp (.inr ℝ _ _)) u := hasFDerivAt_sliceU hφ
  have hsplit : (dx, du) = (dx, (0 : UIdx → ℝ)) + ((0 : XIdx → ℝ), du) := by simp
  rw [hsplit, map_add, partialGradX_def, partialGradU_def,
    ← fderiv_eq_dotProduct_coordGrad (fun x' ↦ φ x' u) x dx,
    ← fderiv_eq_dotProduct_coordGrad (fun u' ↦ φ x u') u du, hx.fderiv, hu.fderiv]
  rfl

/-- Joint Fréchet derivative decomposition of a differentiable vector-valued map `r(x, u)`. -/
theorem fderiv_uncurry_vec [Fintype XIdx] [Fintype UIdx] [Finite RIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {r : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hr : DifferentiableAt ℝ (Function.uncurry r) (x, u)) (dx : XIdx → ℝ) (du : UIdx → ℝ) :
    fderiv ℝ (Function.uncurry r) (x, u) (dx, du) =
      partialJacX r x u *ᵥ dx + partialJacU r x u *ᵥ du := by
  cases nonempty_fintype RIdx
  have hx : HasFDerivAt (fun x' ↦ r x' u)
      ((fderiv ℝ (Function.uncurry r) (x, u)).comp (.inl ℝ _ _)) x := hasFDerivAt_sliceX hr
  have hu : HasFDerivAt (fun u' ↦ r x u')
      ((fderiv ℝ (Function.uncurry r) (x, u)).comp (.inr ℝ _ _)) u := hasFDerivAt_sliceU hr
  have hsplit : (dx, du) = (dx, (0 : UIdx → ℝ)) + ((0 : XIdx → ℝ), du) := by simp
  rw [hsplit, map_add, partialJacX_def, partialJacU_def,
    coordJacobian_mulVec hx.differentiableAt dx, coordJacobian_mulVec hu.differentiableAt du,
    hx.fderiv, hu.fderiv]
  rfl

/-- Composite chain rule for the gradient of a reduced scalar function `u' ↦ φ (xMap u') u'`. -/
theorem coordGrad_comp_stateMap [Fintype XIdx] [Finite UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    {φ : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ}
    (hφ : DifferentiableAt ℝ (Function.uncurry φ) (xMap u, u))
    (hx : DifferentiableAt ℝ xMap u) :
    coordGrad (fun u' ↦ φ (xMap u') u') u =
      partialGradU φ (xMap u) u + (coordJacobian xMap u)ᵀ *ᵥ partialGradX φ (xMap u) u := by
  cases nonempty_fintype UIdx
  have hpair : HasFDerivAt (fun u' ↦ (xMap u', u'))
      ((fderiv ℝ xMap u).prod (ContinuousLinearMap.id ℝ (UIdx → ℝ))) u :=
    hx.hasFDerivAt.prodMk (hasFDerivAt_id u)
  have hcomp : HasFDerivAt (fun u' ↦ φ (xMap u') u')
      ((fderiv ℝ (Function.uncurry φ) (xMap u, u)).comp
        ((fderiv ℝ xMap u).prod (ContinuousLinearMap.id ℝ (UIdx → ℝ)))) u :=
    HasFDerivAt.comp (g := Function.uncurry φ) (f := fun u' ↦ (xMap u', u')) u hφ.hasFDerivAt hpair
  ext j
  rw [coordGrad_apply, hcomp.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
    fderiv_uncurry_scalar hφ, Pi.add_apply]
  have h2 : partialGradU φ (xMap u) u ⬝ᵥ Pi.single j 1 = partialGradU φ (xMap u) u j := by
    simp [dotProduct, Pi.single_apply]
  have h1 : partialGradX φ (xMap u) u ⬝ᵥ fderiv ℝ xMap u (Pi.single j 1) =
      ((coordJacobian xMap u)ᵀ *ᵥ partialGradX φ (xMap u) u) j := by
    rw [Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.transpose_apply, coordJacobian_apply_eq_fderiv hx, mul_comm]
  rw [h1, h2, add_comm]

/-- Composite chain rule for the Jacobian of a reduced vector map `u' ↦ r (xMap u') u'`. -/
theorem coordJacobian_comp_stateMap [Fintype XIdx] [Finite UIdx] [Finite RIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {r : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ}
    (hr : DifferentiableAt ℝ (Function.uncurry r) (xMap u, u))
    (hx : DifferentiableAt ℝ xMap u) :
    coordJacobian (fun u' ↦ r (xMap u') u') u =
      partialJacU r (xMap u) u + partialJacX r (xMap u) u * coordJacobian xMap u := by
  cases nonempty_fintype UIdx
  cases nonempty_fintype RIdx
  have hpair : HasFDerivAt (fun u' ↦ (xMap u', u'))
      ((fderiv ℝ xMap u).prod (ContinuousLinearMap.id ℝ (UIdx → ℝ))) u :=
    hx.hasFDerivAt.prodMk (hasFDerivAt_id u)
  have hcomp : HasFDerivAt (fun u' ↦ r (xMap u') u')
      ((fderiv ℝ (Function.uncurry r) (xMap u, u)).comp
        ((fderiv ℝ xMap u).prod (ContinuousLinearMap.id ℝ (UIdx → ℝ)))) u :=
    HasFDerivAt.comp (g := Function.uncurry r) (f := fun u' ↦ (xMap u', u')) u hr.hasFDerivAt hpair
  ext i j
  rw [coordJacobian_apply_eq_fderiv hcomp.differentiableAt, hcomp.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderiv_uncurry_vec hr, Pi.add_apply, Matrix.add_apply]
  have h2 : (partialJacU r (xMap u) u *ᵥ Pi.single j 1) i = partialJacU r (xMap u) u i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h1 : (partialJacX r (xMap u) u *ᵥ fderiv ℝ xMap u (Pi.single j 1)) i =
      (partialJacX r (xMap u) u * coordJacobian xMap u) i j := by
    rw [Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [coordJacobian_apply_eq_fderiv hx]
  rw [h1, h2, add_comm]

end PartialCalculus

/-! ### 3. Coordinate Smooth Implicit Function Theorem and Newton State Step -/

section SmoothImplicitFunction

variable {XIdx UIdx : Type*}

/-- Invertibility of `partialJacX g x u` is equivalent to nonvanishing of its determinant. -/
theorem isUnit_partialJacX_iff_det_ne_zero [Fintype XIdx] [DecidableEq XIdx]
    (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    IsUnit (partialJacX g x u) ↔ (partialJacX g x u).det ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

private noncomputable def matrixToCLE [Fintype XIdx] [DecidableEq XIdx]
    {A : Matrix XIdx XIdx ℝ} (hA : IsUnit A) :
    (XIdx → ℝ) ≃L[ℝ] (XIdx → ℝ) :=
  let hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA
  LinearEquiv.toContinuousLinearEquiv <|
    LinearEquiv.ofLinearMap (Matrix.mulVecLin A) (Matrix.mulVecLin A⁻¹)
      (by rw [← Matrix.mulVecLin_mul, Matrix.mul_nonsing_inv _ hdet, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Matrix.nonsing_inv_mul _ hdet, Matrix.mulVecLin_one])

/-- Openness of the locus where `partialJacX g p.1 p.2` is invertible inside an open set `Ω` on
which `g` is $C^n$ (`n ≠ 0`). -/
theorem isOpen_isUnit_partialJacX_inter [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {Ω : Set ((XIdx → ℝ) × (UIdx → ℝ))} {n : ℕ∞ω}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n (Function.uncurry g) Ω) (hn : n ≠ 0) :
    IsOpen {p ∈ Ω | IsUnit (partialJacX g p.1 p.2)} := by
  classical
  have h1 : (1 : ℕ∞ω) ≤ n := ENat.one_le_iff_ne_zero_withTop.mpr hn
  have hfderiv_cont : ContinuousOn (fderiv ℝ (Function.uncurry g)) Ω :=
    (hg.of_le h1).continuousOn_fderiv_of_isOpen hΩ (by simp)
  have hentry : ∀ i j : XIdx, ContinuousOn (fun p ↦ partialJacX g p.1 p.2 i j) Ω := by
    intro i j
    let ev : (((XIdx → ℝ) × (UIdx → ℝ)) →L[ℝ] (XIdx → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.apply ℝ (XIdx → ℝ) (Pi.single j (1 : ℝ), (0 : UIdx → ℝ)))
    refine (ev.continuous.comp_continuousOn hfderiv_cont).congr fun p hp ↦ ?_
    have hdiff : DifferentiableAt ℝ (Function.uncurry g) p :=
      (hg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt hn
    have hvec := congr_fun (fderiv_uncurry_vec hdiff (Pi.single j 1) 0) i
    have hmul : (partialJacX g p.1 p.2 *ᵥ Pi.single j 1) i = partialJacX g p.1 p.2 i j := by
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    have hres : partialJacX g p.1 p.2 i j =
        fderiv ℝ (Function.uncurry g) p (Pi.single j 1, 0) i := by
      simpa [hmul] using hvec.symm
    exact hres
  have hdet_cont : ContinuousOn
      (fun p : (XIdx → ℝ) × (UIdx → ℝ) ↦ (partialJacX g p.1 p.2).det) Ω := by
    have heq : (fun p : (XIdx → ℝ) × (UIdx → ℝ) ↦ (partialJacX g p.1 p.2).det) =
        fun p ↦ ∑ σ : Equiv.Perm XIdx,
          ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : XIdx, partialJacX g p.1 p.2 (σ i) i := by
      ext p; simp [Matrix.det_apply']
    rw [heq]
    exact continuousOn_finsetSum _ fun σ _ ↦ continuousOn_const.mul <|
      continuousOn_finsetProd _ fun i _ ↦ hentry (σ i) i
  have hpre : {p ∈ Ω | IsUnit (partialJacX g p.1 p.2)} =
      Ω ∩ (fun p : (XIdx → ℝ) × (UIdx → ℝ) ↦ (partialJacX g p.1 p.2).det) ⁻¹' {t : ℝ | t ≠ 0} := by
    ext p; simp [isUnit_partialJacX_iff_det_ne_zero]
  rw [hpre]
  exact hdet_cont.isOpen_inter_preimage hΩ isOpen_ne

/-- **Coordinate Smooth Implicit Function Theorem**: given a $C^n$ (`n ≠ 0`) equation
`g(x, u) = 0` on an open set `Ω` with `(x₀, u₀) ∈ Ω`, `g x₀ u₀ = 0`, and invertible
`partialJacX g x₀ u₀`, there exist open neighborhoods `W` of `u₀` and `V ⊆ Ω` of `(x₀, u₀)` and a
$C^n$ state branch `xMap` on `W` uniquely parametrizing the zeros of `g` in `V`. -/
theorem exists_implicitStateMap [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {Ω : Set ((XIdx → ℝ) × (UIdx → ℝ))} {n : ℕ∞ω}
    {x₀ : XIdx → ℝ} {u₀ : UIdx → ℝ}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n (Function.uncurry g) Ω) (hn : n ≠ 0)
    (hmem : (x₀, u₀) ∈ Ω) (hzero : g x₀ u₀ = 0) (hJ : IsUnit (partialJacX g x₀ u₀)) :
    ∃ (W : Set (UIdx → ℝ)) (V : Set ((XIdx → ℝ) × (UIdx → ℝ)))
      (xMap : (UIdx → ℝ) → (XIdx → ℝ)),
      IsOpen W ∧ IsOpen V ∧ (x₀, u₀) ∈ V ∧ V ⊆ Ω ∧ u₀ ∈ W ∧ xMap u₀ = x₀ ∧
      ContDiffOn ℝ n xMap W ∧
      (∀ u ∈ W, (xMap u, u) ∈ V ∧ g (xMap u) u = 0 ∧ IsUnit (partialJacX g (xMap u) u)) ∧
      (∀ x u, (x, u) ∈ V → (g x u = 0 ↔ u ∈ W ∧ x = xMap u)) := by
  classical
  let Ω' : Set ((UIdx → ℝ) × (XIdx → ℝ)) := Prod.swap ⁻¹' Ω
  let f : (UIdx → ℝ) × (XIdx → ℝ) → (XIdx → ℝ) := Function.uncurry g ∘ Prod.swap
  have hΩ' : IsOpen Ω' := hΩ.preimage continuous_swap
  have hu₀x₀ : (u₀, x₀) ∈ Ω' := hmem
  have hf : ContDiffOn ℝ n f Ω' :=
    hg.comp (contDiff_snd.prodMk contDiff_fst).contDiffOn fun _ hp ↦ hp
  have hf_diff : DifferentiableAt ℝ f (u₀, x₀) :=
    (hf.contDiffAt (hΩ'.mem_nhds hu₀x₀)).differentiableAt hn
  have hg_diff : DifferentiableAt ℝ (Function.uncurry g) (x₀, u₀) :=
    (hg.contDiffAt (hΩ.mem_nhds hmem)).differentiableAt hn
  have hi :
      (fderiv ℝ f (u₀, x₀) ∘L ContinuousLinearMap.inr ℝ (UIdx → ℝ) (XIdx → ℝ)).IsInvertible := by
    refine ⟨matrixToCLE hJ, ?_⟩
    ext dx i
    have hslice : HasFDerivAt (fun x' ↦ g x' u₀)
        (fderiv ℝ f (u₀, x₀) ∘L ContinuousLinearMap.inr ℝ (UIdx → ℝ) (XIdx → ℝ)) x₀ :=
      hasFDerivAt_sliceU hf_diff
    have hslice2 : HasFDerivAt (fun x' ↦ g x' u₀)
        (fderiv ℝ (Function.uncurry g) (x₀, u₀) ∘L ContinuousLinearMap.inl ℝ (XIdx → ℝ) (UIdx → ℝ))
        x₀ :=
      hasFDerivAt_sliceX hg_diff
    have h1 := congr_fun (DFunLike.congr_fun (hslice.unique hslice2) dx) i
    have h2 := congr_fun (fderiv_uncurry_vec hg_diff dx 0) i
    have h3 : (fderiv ℝ f (u₀, x₀) ∘L ContinuousLinearMap.inr ℝ (UIdx → ℝ) (XIdx → ℝ)) dx i =
        (partialJacX g x₀ u₀ *ᵥ dx) i := h1.trans (by simpa using h2)
    simpa [matrixToCLE] using h3.symm
  obtain ⟨U₁, hU₁_open, hu₀U₁, hcdU₁⟩ :=
    hf.exists_isOpen_contDiffOn_implicitFunction hΩ' hu₀x₀ hn hi
  let hfu := hf.contDiffAt (hΩ'.mem_nhds hu₀x₀)
  let xMap : (UIdx → ℝ) → (XIdx → ℝ) := hfu.implicitFunction hn hi
  have hx₀ : xMap u₀ = x₀ := hfu.implicitFunction_apply_self hn hi
  have hev_all : ∀ᶠ p : (UIdx → ℝ) × (XIdx → ℝ) in 𝓝 (u₀, x₀),
      p ∈ Ω' ∧ (g p.2 p.1 = 0 ↔ p.2 = xMap p.1) := by
    filter_upwards [hΩ'.mem_nhds hu₀x₀, hfu.eventually_apply_eq_iff_implicitFunction hn hi]
      with p hp hiff
    have hf0 : f (u₀, x₀) = 0 := hzero
    refine ⟨hp, ?_⟩
    change f p = 0 ↔ p.2 = xMap p.1
    rw [← hf0, hiff, eq_comm]
  rw [nhds_prod_eq, Filter.eventually_prod_iff] at hev_all
  obtain ⟨P_u, hPu, P_x, hPx, hProd⟩ := hev_all
  obtain ⟨W₁, hW₁_sub, hW₁_open, hu₀W₁⟩ := mem_nhds_iff.mp hPu
  obtain ⟨V₁, hV₁_sub, hV₁_open, hx₀V₁⟩ := mem_nhds_iff.mp hPx
  let U₂ : Set (UIdx → ℝ) := U₁ ∩ W₁
  have hU₂_open : IsOpen U₂ := hU₁_open.inter hW₁_open
  have hpair_cont : ContinuousOn (fun u ↦ (xMap u, u)) U₂ :=
    (hcdU₁.continuousOn.mono Set.inter_subset_left).prodMk continuousOn_id
  let Good : Set ((XIdx → ℝ) × (UIdx → ℝ)) :=
    (V₁ ×ˢ W₁) ∩ {p ∈ Ω | IsUnit (partialJacX g p.1 p.2)}
  have hGood_open : IsOpen Good :=
    (hV₁_open.prod hW₁_open).inter (isOpen_isUnit_partialJacX_inter hΩ hg hn)
  let W : Set (UIdx → ℝ) := U₂ ∩ (fun u ↦ (xMap u, u)) ⁻¹' Good
  have hW_open : IsOpen W := hpair_cont.isOpen_inter_preimage hU₂_open hGood_open
  have hu₀W : u₀ ∈ W := by
    refine ⟨⟨hu₀U₁, hu₀W₁⟩, ⟨?_, hu₀W₁⟩, ?_, ?_⟩ <;> simp [hx₀, hx₀V₁, hmem, hJ]
  let V : Set ((XIdx → ℝ) × (UIdx → ℝ)) := V₁ ×ˢ W
  refine ⟨W, V, xMap, hW_open, hV₁_open.prod hW_open, ⟨hx₀V₁, hu₀W⟩,
    fun p hp ↦ (hProd (hW₁_sub hp.2.1.2) (hV₁_sub hp.1)).1,
    hu₀W, hx₀, hcdU₁.mono (fun _ hu ↦ hu.1.1), ?_, ?_⟩
  · intro u hu
    have hxV₁ : xMap u ∈ V₁ := hu.2.1.1
    exact ⟨⟨hxV₁, hu⟩, (hProd (hW₁_sub hu.1.2) (hV₁_sub hxV₁)).2.mpr rfl, hu.2.2.2⟩
  · intro x u hxu
    have hiff := (hProd (hW₁_sub hxu.2.1.2) (hV₁_sub hxu.1)).2
    simp [hxu.2, hiff]

/-- A local $C^n$ implicit state chart parametrizing zeros of `g(x, u) = 0` over an open control
domain with invertible state Jacobian at every point of the graph. -/
@[ext] structure ImplicitStateChart {XIdx UIdx : Type*} [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (n : ℕ∞ω) where
  /-- Open control domain on which the implicit state map is defined. -/
  domain : Set (UIdx → ℝ)
  /-- Smooth implicit state branch `u ↦ x(u)`. -/
  stateMap : (UIdx → ℝ) → (XIdx → ℝ)
  /-- Openness of `domain`. -/
  isOpen_domain : IsOpen domain
  /-- $C^n$ regularity of `stateMap` on `domain`. -/
  contDiffOn_stateMap : ContDiffOn ℝ n stateMap domain
  /-- Exact constraint satisfaction `g (stateMap u) u = 0` on `domain`. -/
  eq_zero : ∀ u ∈ domain, g (stateMap u) u = 0
  /-- Invertibility of the state Jacobian along the chart. -/
  isUnit_jacX : ∀ u ∈ domain, IsUnit (partialJacX g (stateMap u) u)

lemma ImplicitStateChart.contDiffAt_stateMap [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {n : ℕ∞ω}
    (chart : ImplicitStateChart g n) {u : UIdx → ℝ} (hu : u ∈ chart.domain) :
    ContDiffAt ℝ n chart.stateMap u :=
  chart.contDiffOn_stateMap.contDiffAt (chart.isOpen_domain.mem_nhds hu)

lemma ImplicitStateChart.differentiableAt_stateMap [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {n : ℕ∞ω}
    (chart : ImplicitStateChart g n) {u : UIdx → ℝ} (hu : u ∈ chart.domain) (hn : n ≠ 0) :
    DifferentiableAt ℝ chart.stateMap u :=
  (chart.contDiffAt_stateMap hu).differentiableAt hn

lemma ImplicitStateChart.eventually_eq_zero [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {n : ℕ∞ω}
    (chart : ImplicitStateChart g n) {u : UIdx → ℝ} (hu : u ∈ chart.domain) :
    ∀ᶠ u' in 𝓝 u, g (chart.stateMap u') u' = 0 :=
  Filter.Eventually.mono (chart.isOpen_domain.mem_nhds hu) chart.eq_zero

/-- Canonical `ImplicitStateChart g n` around a regular zero `(x₀, u₀) ∈ Ω` constructed via
`exists_implicitStateMap`. -/
noncomputable def ImplicitStateChart.ofRegularZero [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {Ω : Set ((XIdx → ℝ) × (UIdx → ℝ))} {n : ℕ∞ω}
    {x₀ : XIdx → ℝ} {u₀ : UIdx → ℝ}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n (Function.uncurry g) Ω) (hn : n ≠ 0)
    (hmem : (x₀, u₀) ∈ Ω) (hzero : g x₀ u₀ = 0) (hJ : IsUnit (partialJacX g x₀ u₀)) :
    ImplicitStateChart g n :=
  let h := exists_implicitStateMap hΩ hg hn hmem hzero hJ
  let W := h.choose
  let hV := h.choose_spec.choose_spec
  let xMap := hV.choose
  let hspec := hV.choose_spec
  ⟨W, xMap, hspec.1, hspec.2.2.2.2.2.2.1, fun u hu ↦ (hspec.2.2.2.2.2.2.2.1 u hu).2.1,
    fun u hu ↦ (hspec.2.2.2.2.2.2.2.1 u hu).2.2⟩

theorem ImplicitStateChart.mem_domain_ofRegularZero [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {Ω : Set ((XIdx → ℝ) × (UIdx → ℝ))} {n : ℕ∞ω}
    {x₀ : XIdx → ℝ} {u₀ : UIdx → ℝ}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n (Function.uncurry g) Ω) (hn : n ≠ 0)
    (hmem : (x₀, u₀) ∈ Ω) (hzero : g x₀ u₀ = 0) (hJ : IsUnit (partialJacX g x₀ u₀)) :
    u₀ ∈ (ImplicitStateChart.ofRegularZero hΩ hg hn hmem hzero hJ).domain :=
  (exists_implicitStateMap hΩ hg hn hmem hzero hJ).choose_spec.choose_spec.choose_spec.2.2.2.2.1

@[simp] theorem ImplicitStateChart.stateMap_ofRegularZero_self [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {Ω : Set ((XIdx → ℝ) × (UIdx → ℝ))} {n : ℕ∞ω}
    {x₀ : XIdx → ℝ} {u₀ : UIdx → ℝ}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ n (Function.uncurry g) Ω) (hn : n ≠ 0)
    (hmem : (x₀, u₀) ∈ Ω) (hzero : g x₀ u₀ = 0) (hJ : IsUnit (partialJacX g x₀ u₀)) :
    (ImplicitStateChart.ofRegularZero hΩ hg hn hmem hzero hJ).stateMap u₀ = x₀ :=
  (exists_implicitStateMap hΩ hg hn hmem hzero hJ).choose_spec.choose_spec.choose_spec.2.2.2.2.2.1

/-- Parametric Newton state update `x ↦ x - (∇_x g(x, u))⁻¹ g(x, u)`. -/
noncomputable def newtonStateStep [Fintype XIdx] [DecidableEq XIdx]
    (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (u : UIdx → ℝ) (x : XIdx → ℝ) : XIdx → ℝ :=
  x - (partialJacX g x u)⁻¹ *ᵥ g x u

lemma newtonStateStep_def [Fintype XIdx] [DecidableEq XIdx]
    (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (u : UIdx → ℝ) (x : XIdx → ℝ) :
    newtonStateStep g u x = x - (partialJacX g x u)⁻¹ *ᵥ g x u := rfl

@[simp, grind =] lemma newtonStateStep_apply [Fintype XIdx] [DecidableEq XIdx]
    (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (u : UIdx → ℝ) (x : XIdx → ℝ) (i : XIdx) :
    newtonStateStep g u x i = x i - ((partialJacX g x u)⁻¹ *ᵥ g x u) i := rfl

@[simp] theorem newtonStateStep_of_eq_zero [Fintype XIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ} {x : XIdx → ℝ}
    (hg : g x u = 0) :
    newtonStateStep g u x = x := by
  simp [newtonStateStep_def, hg]

/-- At any regular state-control pair where `partialJacX g x u` is invertible, `x` is a fixed point
of `newtonStateStep g u` if and only if `g x u = 0`. -/
theorem newtonStateStep_eq_self_iff [Fintype XIdx] [DecidableEq XIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ} {x : XIdx → ℝ}
    (hJ : IsUnit (partialJacX g x u)) :
    newtonStateStep g u x = x ↔ g x u = 0 := by
  refine ⟨fun hfix ↦ ?_, newtonStateStep_of_eq_zero⟩
  have hzero : (partialJacX g x u)⁻¹ *ᵥ g x u = 0 := sub_eq_self.mp hfix
  have hdet : IsUnit (partialJacX g x u).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  calc
    g x u = (1 : Matrix XIdx XIdx ℝ) *ᵥ g x u := (Matrix.one_mulVec _).symm
    _ = (partialJacX g x u * (partialJacX g x u)⁻¹) *ᵥ g x u := by
      rw [Matrix.mul_nonsing_inv _ hdet]
    _ = partialJacX g x u *ᵥ ((partialJacX g x u)⁻¹ *ᵥ g x u) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hzero, Matrix.mulVec_zero]

end SmoothImplicitFunction

/-! ### 4. First-Order Sensitivity Matrix, Forward Tangent, and Adjoint Gradient -/

section FirstOrderAdjoint

variable {XIdx UIdx RIdx : Type*}

/-- First-order implicit state sensitivity matrix `S = -(∇_x g(x, u))⁻¹ (∇_u g(x, u))`. -/
noncomputable def sensitivityMatrix [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    Matrix XIdx UIdx ℝ :=
  -(partialJacX g x u)⁻¹ * partialJacU g x u

lemma sensitivityMatrix_def [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (x : XIdx → ℝ) (u : UIdx → ℝ) :
    sensitivityMatrix g x u = -(partialJacX g x u)⁻¹ * partialJacU g x u := rfl

theorem partialJacX_mul_sensitivityMatrix [Fintype XIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hJ : IsUnit (partialJacX g x u)) :
    partialJacX g x u * sensitivityMatrix g x u = -partialJacU g x u := by
  have hdet : IsUnit (partialJacX g x u).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  rw [sensitivityMatrix_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]

/-- Along any differentiable implicit state branch solving `g (xMap u') u' = 0` near `u` with
invertible state Jacobian, `coordJacobian xMap u = sensitivityMatrix g (xMap u) u`. -/
theorem coordJacobian_eq_sensitivityMatrix [Fintype XIdx] [Finite UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ}
    (hg_ev : ∀ᶠ u' in 𝓝 u, g (xMap u') u' = 0)
    (hg : DifferentiableAt ℝ (Function.uncurry g) (xMap u, u))
    (hx : DifferentiableAt ℝ xMap u)
    (hJ : IsUnit (partialJacX g (xMap u) u)) :
    coordJacobian xMap u = sensitivityMatrix g (xMap u) u := by
  have hzero : coordJacobian (fun u' ↦ g (xMap u') u') u = 0 := by
    rw [coordJacobian_congr hg_ev, coordJacobian_const]
  rw [coordJacobian_comp_stateMap hg hx] at hzero
  have hmul : partialJacX g (xMap u) u * coordJacobian xMap u = -partialJacU g (xMap u) u :=
    eq_neg_of_add_eq_zero_right hzero
  have hdet : IsUnit (partialJacX g (xMap u) u).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  calc
    coordJacobian xMap u = (1 : Matrix XIdx XIdx ℝ) * coordJacobian xMap u :=
      (Matrix.one_mul _).symm
    _ = ((partialJacX g (xMap u) u)⁻¹ * partialJacX g (xMap u) u) * coordJacobian xMap u := by
      rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (partialJacX g (xMap u) u)⁻¹ * (partialJacX g (xMap u) u * coordJacobian xMap u) :=
      Matrix.mul_assoc _ _ _
    _ = (partialJacX g (xMap u) u)⁻¹ * (-partialJacU g (xMap u) u) := by rw [hmul]
    _ = sensitivityMatrix g (xMap u) u := by
      rw [sensitivityMatrix_def, Matrix.mul_neg, Matrix.neg_mul]

/-- Forward tangent predicate `(∇_x g(x, u)) z + (∇_u g(x, u)) w = 0`. -/
def IsForwardTangent [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (x : XIdx → ℝ) (u w : UIdx → ℝ)
    (z : XIdx → ℝ) : Prop :=
  partialJacX g x u *ᵥ z + partialJacU g x u *ᵥ w = 0

@[simp, grind =] lemma isForwardTangent_iff [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (x : XIdx → ℝ) (u w : UIdx → ℝ) (z : XIdx → ℝ) :
    IsForwardTangent g x u w z ↔ partialJacX g x u *ᵥ z + partialJacU g x u *ᵥ w = 0 :=
  Iff.rfl

/-- Closed-form forward state tangent `z = sensitivityMatrix g x u *ᵥ w`. -/
noncomputable def forwardTangent [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (x : XIdx → ℝ) (u w : UIdx → ℝ) : XIdx → ℝ :=
  sensitivityMatrix g x u *ᵥ w

lemma forwardTangent_def [Fintype XIdx] [Fintype UIdx] [DecidableEq XIdx] [DecidableEq UIdx]
    (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)) (x : XIdx → ℝ) (u w : UIdx → ℝ) :
    forwardTangent g x u w = sensitivityMatrix g x u *ᵥ w := rfl

theorem isForwardTangent_forwardTangent [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hJ : IsUnit (partialJacX g x u)) (w : UIdx → ℝ) :
    IsForwardTangent g x u w (forwardTangent g x u w) := by
  rw [isForwardTangent_iff, forwardTangent_def, Matrix.mulVec_mulVec,
    partialJacX_mul_sensitivityMatrix hJ, Matrix.neg_mulVec, neg_add_cancel]

/-- Characterization of forward tangents via `sensitivityMatrix` when `partialJacX g x u` is
invertible. -/
theorem eq_sensitivityMatrix_mulVec_iff_isForwardTangent [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {x : XIdx → ℝ} {u w : UIdx → ℝ} {z : XIdx → ℝ}
    (hJ : IsUnit (partialJacX g x u)) :
    z = sensitivityMatrix g x u *ᵥ w ↔ IsForwardTangent g x u w z := by
  refine ⟨fun hz ↦ hz ▸ isForwardTangent_forwardTangent hJ w, fun htan ↦ ?_⟩
  have hdet : IsUnit (partialJacX g x u).det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hmul : partialJacX g x u *ᵥ z = -(partialJacU g x u *ᵥ w) :=
    eq_neg_of_add_eq_zero_left htan
  calc
    z = (1 : Matrix XIdx XIdx ℝ) *ᵥ z := (Matrix.one_mulVec _).symm
    _ = ((partialJacX g x u)⁻¹ * partialJacX g x u) *ᵥ z := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = (partialJacX g x u)⁻¹ *ᵥ (partialJacX g x u *ᵥ z) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = (partialJacX g x u)⁻¹ *ᵥ (-(partialJacU g x u *ᵥ w)) := by rw [hmul]
    _ = sensitivityMatrix g x u *ᵥ w := by
      rw [sensitivityMatrix_def, Matrix.neg_mul, Matrix.neg_mulVec, Matrix.mulVec_neg,
        Matrix.mulVec_mulVec]

/-- Unique solvability of the forward tangent equation when `partialJacX g x u` is invertible. -/
theorem existsUnique_isForwardTangent [Fintype XIdx] [Fintype UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)} {x : XIdx → ℝ} {u : UIdx → ℝ}
    (hJ : IsUnit (partialJacX g x u)) (w : UIdx → ℝ) :
    ∃! z : XIdx → ℝ, IsForwardTangent g x u w z :=
  ⟨forwardTangent g x u w, isForwardTangent_forwardTangent hJ w,
    fun _ hz ↦ (eq_sensitivityMatrix_mulVec_iff_isForwardTangent hJ).mpr hz⟩

/-- First-order adjoint equation `(∇_x g(x, u))ᵀ λ = -∇_x c(x, u)`. -/
def IsFirstOrderAdjoint [Fintype XIdx] [DecidableEq XIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) (lam : XIdx → ℝ) : Prop :=
  (partialJacX g x u)ᵀ *ᵥ lam = -partialGradX c x u

@[simp, grind =] lemma isFirstOrderAdjoint_iff [Fintype XIdx] [DecidableEq XIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) (lam : XIdx → ℝ) :
    IsFirstOrderAdjoint c g x u lam ↔ (partialJacX g x u)ᵀ *ᵥ lam = -partialGradX c x u :=
  Iff.rfl

/-- Closed-form first-order adjoint multiplier `λ = -((∇_x g(x, u))ᵀ)⁻¹ ∇_x c(x, u)`. -/
noncomputable def firstOrderAdjoint [Fintype XIdx] [DecidableEq XIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) : XIdx → ℝ :=
  -((partialJacX g x u)ᵀ)⁻¹ *ᵥ partialGradX c x u

lemma firstOrderAdjoint_def [Fintype XIdx] [DecidableEq XIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) :
    firstOrderAdjoint c g x u = -((partialJacX g x u)ᵀ)⁻¹ *ᵥ partialGradX c x u := rfl

theorem isFirstOrderAdjoint_firstOrderAdjoint [Fintype XIdx] [DecidableEq XIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} (hJ : IsUnit (partialJacX g x u)) :
    IsFirstOrderAdjoint c g x u (firstOrderAdjoint c g x u) := by
  have hdet : IsUnit ((partialJacX g x u)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  rw [isFirstOrderAdjoint_iff, firstOrderAdjoint_def, Matrix.neg_mulVec, Matrix.mulVec_neg,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

theorem eq_firstOrderAdjoint_iff_isFirstOrderAdjoint [Fintype XIdx] [DecidableEq XIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} {lam : XIdx → ℝ} (hJ : IsUnit (partialJacX g x u)) :
    lam = firstOrderAdjoint c g x u ↔ IsFirstOrderAdjoint c g x u lam := by
  refine ⟨fun h ↦ h ▸ isFirstOrderAdjoint_firstOrderAdjoint hJ, fun hlam ↦ ?_⟩
  have hdet : IsUnit ((partialJacX g x u)ᵀ).det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hJ
  calc
    lam = (1 : Matrix XIdx XIdx ℝ) *ᵥ lam := (Matrix.one_mulVec _).symm
    _ = (((partialJacX g x u)ᵀ)⁻¹ * (partialJacX g x u)ᵀ) *ᵥ lam := by
      rw [Matrix.nonsing_inv_mul _ hdet]
    _ = ((partialJacX g x u)ᵀ)⁻¹ *ᵥ ((partialJacX g x u)ᵀ *ᵥ lam) :=
      (Matrix.mulVec_mulVec _ _ _).symm
    _ = ((partialJacX g x u)ᵀ)⁻¹ *ᵥ (-partialGradX c x u) := by rw [hlam]
    _ = firstOrderAdjoint c g x u := by
      rw [firstOrderAdjoint_def, Matrix.neg_mulVec, Matrix.mulVec_neg]

/-- Unique solvability of the first-order adjoint equation when `partialJacX g x u` is
invertible. -/
theorem existsUnique_isFirstOrderAdjoint [Fintype XIdx] [DecidableEq XIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} (hJ : IsUnit (partialJacX g x u)) :
    ∃! lam : XIdx → ℝ, IsFirstOrderAdjoint c g x u lam :=
  ⟨firstOrderAdjoint c g x u, isFirstOrderAdjoint_firstOrderAdjoint hJ,
    fun _ hlam ↦ (eq_firstOrderAdjoint_iff_isFirstOrderAdjoint hJ).mpr hlam⟩

/-- Reduced Lagrangian `ℓ(x, u, λ) = c(x, u) + g(x, u) · λ`. -/
def reducedLagrangian [Fintype XIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) (lam : XIdx → ℝ) : ℝ :=
  c x u + g x u ⬝ᵥ lam

lemma reducedLagrangian_def [Fintype XIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) (g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ))
    (x : XIdx → ℝ) (u : UIdx → ℝ) (lam : XIdx → ℝ) :
    reducedLagrangian c g x u lam = c x u + g x u ⬝ᵥ lam := rfl

@[simp] theorem reducedLagrangian_of_eq_zero [Fintype XIdx]
    (c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ) {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} (hg : g x u = 0) (lam : XIdx → ℝ) :
    reducedLagrangian c g x u lam = c x u := by
  simp [reducedLagrangian_def, hg]

theorem partialGradX_reducedLagrangian [Fintype XIdx] [DecidableEq XIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} (lam : XIdx → ℝ)
    (hc : DifferentiableAt ℝ (fun x' ↦ c x' u) x)
    (hg : DifferentiableAt ℝ (fun x' ↦ g x' u) x) :
    partialGradX (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u =
      partialGradX c x u + (partialJacX g x u)ᵀ *ᵥ lam := by
  have hdot : DifferentiableAt ℝ (fun x' ↦ g x' u ⬝ᵥ lam) x := by
    have hsum : (fun x' ↦ g x' u ⬝ᵥ lam) = fun x' ↦ ∑ k : XIdx, lam k * g x' u k := by
      ext x'; simp [dotProduct, mul_comm]
    rw [hsum]
    exact DifferentiableAt.fun_sum fun k _ ↦ ((differentiableAt_pi.mp hg) k).const_mul (lam k)
  rw [partialGradX_def]
  change coordGrad (fun x' ↦ c x' u + g x' u ⬝ᵥ lam) x = _
  rw [coordGrad_add hc hdot, coordGrad_dotProduct_const hg lam]
  rfl

theorem partialGradU_reducedLagrangian [Fintype XIdx] [Finite UIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} (lam : XIdx → ℝ)
    (hc : DifferentiableAt ℝ (fun u' ↦ c x u') u)
    (hg : DifferentiableAt ℝ (fun u' ↦ g x u') u) :
    partialGradU (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u =
      partialGradU c x u + (partialJacU g x u)ᵀ *ᵥ lam := by
  cases nonempty_fintype UIdx
  have hdot : DifferentiableAt ℝ (fun u' ↦ g x u' ⬝ᵥ lam) u := by
    have hsum : (fun u' ↦ g x u' ⬝ᵥ lam) = fun u' ↦ ∑ k : XIdx, lam k * g x u' k := by
      ext u'; simp [dotProduct, mul_comm]
    rw [hsum]
    exact DifferentiableAt.fun_sum fun k _ ↦ ((differentiableAt_pi.mp hg) k).const_mul (lam k)
  rw [partialGradU_def]
  change coordGrad (fun u' ↦ c x u' + g x u' ⬝ᵥ lam) u = _
  rw [coordGrad_add hc hdot, coordGrad_dotProduct_const hg lam]
  rfl

theorem partialGradX_reducedLagrangian_eq_zero_iff [Fintype XIdx] [DecidableEq XIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {x : XIdx → ℝ} {u : UIdx → ℝ} (lam : XIdx → ℝ)
    (hc : DifferentiableAt ℝ (fun x' ↦ c x' u) x)
    (hg : DifferentiableAt ℝ (fun x' ↦ g x' u) x) :
    partialGradX (fun x' u' ↦ reducedLagrangian c g x' u' lam) x u = 0 ↔
      IsFirstOrderAdjoint c g x u lam := by
  rw [partialGradX_reducedLagrangian lam hc hg, isFirstOrderAdjoint_iff, add_comm,
    add_eq_zero_iff_eq_neg]

/-- **First-Order Adjoint Gradient Theorem (Column Form)**: along any differentiable branch `xMap`
solving `g (xMap u') u' = 0` near `u`, if `lam` satisfies `IsFirstOrderAdjoint c g (xMap u) u lam`,
then `∇_u (c(x(u), u)) = ∇_u c(x(u), u) + (∇_u g(x(u), u))ᵀ λ`. -/
theorem coordGrad_reduced_of_isFirstOrderAdjoint [Fintype XIdx] [Finite UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ} {lam : XIdx → ℝ}
    (hg_ev : ∀ᶠ u' in 𝓝 u, g (xMap u') u' = 0)
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xMap u, u))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (xMap u, u))
    (hx : DifferentiableAt ℝ xMap u)
    (hlam : IsFirstOrderAdjoint c g (xMap u) u lam) :
    coordGrad (fun u' ↦ c (xMap u') u') u =
      partialGradU c (xMap u) u + (partialJacU g (xMap u) u)ᵀ *ᵥ lam := by
  cases nonempty_fintype UIdx
  have heq : (fun u' ↦ c (xMap u') u') =ᶠ[𝓝 u]
      fun u' ↦ reducedLagrangian c g (xMap u') u' lam :=
    hg_ev.mono fun u' hu' ↦ (reducedLagrangian_of_eq_zero c hu' lam).symm
  have hL : DifferentiableAt ℝ (Function.uncurry fun x' u' ↦ reducedLagrangian c g x' u' lam)
      (xMap u, u) := by
    have hsum : (Function.uncurry fun x' u' ↦ reducedLagrangian c g x' u' lam) =
        fun p ↦ Function.uncurry c p + ∑ k : XIdx, lam k * Function.uncurry g p k := by
      ext p; simp [Function.uncurry, reducedLagrangian_def, dotProduct, mul_comm]
    rw [hsum]
    exact hc.add (DifferentiableAt.fun_sum fun k _ ↦
      ((differentiableAt_pi.mp hg) k).const_mul (lam k))
  have hcX := (hasFDerivAt_sliceX hc).differentiableAt
  have hgX := (hasFDerivAt_sliceX hg).differentiableAt
  have hcU := (hasFDerivAt_sliceU hc).differentiableAt
  have hgU := (hasFDerivAt_sliceU hg).differentiableAt
  rw [coordGrad_congr heq, coordGrad_comp_stateMap hL hx,
    partialGradU_reducedLagrangian lam hcU hgU,
    (partialGradX_reducedLagrangian_eq_zero_iff lam hcX hgX).mpr hlam,
    Matrix.mulVec_zero, add_zero]

/-- First-order adjoint gradient formula evaluated at `firstOrderAdjoint c g (xMap u) u`. -/
theorem coordGrad_reduced_eq_firstOrderAdjoint [Fintype XIdx] [Finite UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ}
    (hg_ev : ∀ᶠ u' in 𝓝 u, g (xMap u') u' = 0)
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xMap u, u))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (xMap u, u))
    (hx : DifferentiableAt ℝ xMap u)
    (hJ : IsUnit (partialJacX g (xMap u) u)) :
    coordGrad (fun u' ↦ c (xMap u') u') u =
      partialGradU c (xMap u) u +
        (partialJacU g (xMap u) u)ᵀ *ᵥ firstOrderAdjoint c g (xMap u) u :=
  coordGrad_reduced_of_isFirstOrderAdjoint hg_ev hc hg hx
    (isFirstOrderAdjoint_firstOrderAdjoint hJ)

/-- **First-Order Adjoint Gradient Theorem ($1 \times n_u$ Row-Matrix Form)**:
$\nabla_u f = \nabla_u c + \lambda^\top \nabla_u g$ as `1 × UIdx` row matrices. -/
theorem rowGrad_reduced_of_isFirstOrderAdjoint [Fintype XIdx] [Finite UIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {c : (XIdx → ℝ) → (UIdx → ℝ) → ℝ} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ} {lam : XIdx → ℝ}
    (hg_ev : ∀ᶠ u' in 𝓝 u, g (xMap u') u' = 0)
    (hc : DifferentiableAt ℝ (Function.uncurry c) (xMap u, u))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (xMap u, u))
    (hx : DifferentiableAt ℝ xMap u)
    (hlam : IsFirstOrderAdjoint c g (xMap u) u lam) :
    Matrix.of (fun (_ : Unit) j ↦ coordGrad (fun u' ↦ c (xMap u') u') u j) =
      Matrix.of (fun (_ : Unit) j ↦ partialGradU c (xMap u) u j) +
        Matrix.of (fun (_ : Unit) i ↦ lam i) * partialJacU g (xMap u) u := by
  have hcol := coordGrad_reduced_of_isFirstOrderAdjoint hg_ev hc hg hx hlam
  ext ⟨⟩ j
  have hj := congr_fun hcol j
  simp only [Matrix.of_apply, Matrix.add_apply, Pi.add_apply, Matrix.mul_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply] at hj ⊢
  rw [hj]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- **Reduced Vector-Map Jacobian Theorem**: the Jacobian of `u' ↦ r (xMap u') u'` equals
`∇_u r + (∇_x r) S`. -/
theorem coordJacobian_reduced [Fintype XIdx] [Finite UIdx] [Finite RIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {r : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ}
    (hg_ev : ∀ᶠ u' in 𝓝 u, g (xMap u') u' = 0)
    (hr : DifferentiableAt ℝ (Function.uncurry r) (xMap u, u))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (xMap u, u))
    (hx : DifferentiableAt ℝ xMap u)
    (hJ : IsUnit (partialJacX g (xMap u) u)) :
    coordJacobian (fun u' ↦ r (xMap u') u') u =
      partialJacU r (xMap u) u + partialJacX r (xMap u) u * sensitivityMatrix g (xMap u) u := by
  rw [coordJacobian_comp_stateMap hr hx, coordJacobian_eq_sensitivityMatrix hg_ev hg hx hJ]

/-- **Single-Adjoint-Solve Jacobian-Transpose-Vector Product (JTVP) Theorem**: for any covector
`v : RIdx → ℝ`, `(∇_u (r(x(u), u)))ᵀ v = ∇_u (r · v) + (∇_u g)ᵀ ξ` whenever
`(∇_x g)ᵀ ξ = -(∇_x r)ᵀ v`. -/
theorem transpose_coordJacobian_reduced_mulVec [Fintype XIdx] [Finite UIdx] [Fintype RIdx]
    [DecidableEq XIdx] [DecidableEq UIdx]
    {r : (XIdx → ℝ) → (UIdx → ℝ) → (RIdx → ℝ)} {g : (XIdx → ℝ) → (UIdx → ℝ) → (XIdx → ℝ)}
    {xMap : (UIdx → ℝ) → (XIdx → ℝ)} {u : UIdx → ℝ} {v : RIdx → ℝ} {ξ : XIdx → ℝ}
    (hg_ev : ∀ᶠ u' in 𝓝 u, g (xMap u') u' = 0)
    (hr : DifferentiableAt ℝ (Function.uncurry r) (xMap u, u))
    (hg : DifferentiableAt ℝ (Function.uncurry g) (xMap u, u))
    (hx : DifferentiableAt ℝ xMap u)
    (hξ : (partialJacX g (xMap u) u)ᵀ *ᵥ ξ = -(partialJacX r (xMap u) u)ᵀ *ᵥ v) :
    (coordJacobian (fun u' ↦ r (xMap u') u') u)ᵀ *ᵥ v =
      partialGradU (fun x' u' ↦ r x' u' ⬝ᵥ v) (xMap u) u +
        (partialJacU g (xMap u) u)ᵀ *ᵥ ξ := by
  cases nonempty_fintype UIdx
  have hr_comp : DifferentiableAt ℝ (fun u' ↦ r (xMap u') u') u :=
    DifferentiableAt.comp (g := Function.uncurry r) (f := fun u' ↦ (xMap u', u')) u hr
      (hx.prodMk differentiableAt_id)
  have hc_diff : DifferentiableAt ℝ (Function.uncurry fun x' u' ↦ r x' u' ⬝ᵥ v) (xMap u, u) := by
    have hsum : (Function.uncurry fun x' u' ↦ r x' u' ⬝ᵥ v) =
        fun p ↦ ∑ k : RIdx, v k * Function.uncurry r p k := by
      ext p; simp [Function.uncurry, dotProduct, mul_comm]
    rw [hsum]
    exact DifferentiableAt.fun_sum fun k _ ↦ ((differentiableAt_pi.mp hr) k).const_mul (v k)
  have hlam : IsFirstOrderAdjoint (fun x' u' ↦ r x' u' ⬝ᵥ v) g (xMap u) u ξ := by
    rw [isFirstOrderAdjoint_iff, hξ, partialGradX_def]
    have hrX : DifferentiableAt ℝ (fun x' ↦ r x' u) (xMap u) :=
      (hasFDerivAt_sliceX hr).differentiableAt
    rw [coordGrad_dotProduct_const hrX v, Matrix.neg_mulVec]
    rfl
  rw [← coordGrad_dotProduct_const hr_comp v]
  exact coordGrad_reduced_of_isFirstOrderAdjoint hg_ev hc_diff hg hx hlam

end FirstOrderAdjoint

/-! ### 5. Non-Vacuity and Non-Tautology Witnesses on `Fin 2 → ℝ` -/

section Witnesses

private lemma partialJacX_sub_fin2 (x u : Fin 2 → ℝ) :
    partialJacX (fun x' u' : Fin 2 → ℝ ↦ x' - u') x u = 1 := by
  have hf : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' - u)
      (ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) x :=
    (hasFDerivAt_id x).sub_const u
  ext i j
  rw [partialJacX_def, coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

private lemma partialJacU_sub_fin2 (x u : Fin 2 → ℝ) :
    partialJacU (fun x' u' : Fin 2 → ℝ ↦ x' - u') x u = -1 := by
  have hf : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ x - u')
      (-ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) u := by
    have h : HasFDerivAt (fun u' : Fin 2 → ℝ ↦ x - u')
        ((0 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - ContinuousLinearMap.id ℝ (Fin 2 → ℝ)) u :=
      (hasFDerivAt_const x u).fun_sub (hasFDerivAt_id u)
    simpa only [zero_sub] using h
  ext i j
  rw [partialJacU_def, coordJacobian_apply_eq_fderiv hf.differentiableAt, hf.fderiv]
  simp [Matrix.one_apply, Pi.single_apply]

private lemma partialGradX_proj0_fin2 (x u : Fin 2 → ℝ) :
    partialGradX (fun (x' _ : Fin 2 → ℝ) ↦ x' 0) x u = Pi.single 0 1 := by
  have hf : HasFDerivAt (fun x' : Fin 2 → ℝ ↦ x' 0)
      (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 2)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).hasFDerivAt
  ext i
  rw [partialGradX_apply, hf.fderiv]
  simp [Pi.single_apply, eq_comm]

/-- Non-vacuity witness: there exists a nontrivial `ImplicitStateChart` on `Fin 2 → ℝ`. -/
theorem exists_implicitStateChart_fin2 :
    ∃ chart : ImplicitStateChart (fun x u : Fin 2 → ℝ ↦ x - u) ∞,
      (0 : Fin 2 → ℝ) ∈ chart.domain := by
  refine ⟨⟨Set.univ, id, isOpen_univ, contDiffOn_id, fun u _ ↦ sub_self u, fun u _ ↦ ?_⟩,
    Set.mem_univ 0⟩
  rw [partialJacX_sub_fin2]
  exact isUnit_one

/-- Positive non-vacuity witness for `IsForwardTangent` on `Fin 2 → ℝ`. -/
theorem exists_isForwardTangent_fin2 :
    ∃ z : Fin 2 → ℝ, IsForwardTangent (fun x u : Fin 2 → ℝ ↦ x - u) 0 0 (fun _ ↦ 1) z := by
  refine ⟨fun _ ↦ 1, ?_⟩
  rw [isForwardTangent_iff, partialJacX_sub_fin2, partialJacU_sub_fin2, Matrix.one_mulVec,
    Matrix.neg_mulVec, Matrix.one_mulVec, add_neg_cancel]

/-- Negative non-tautology witness for `IsForwardTangent` on `Fin 2 → ℝ`. -/
theorem exists_not_isForwardTangent_fin2 :
    ∃ z : Fin 2 → ℝ, ¬ IsForwardTangent (fun x u : Fin 2 → ℝ ↦ x - u) 0 0 (fun _ ↦ 1) z := by
  refine ⟨0, ?_⟩
  rw [isForwardTangent_iff, partialJacX_sub_fin2, partialJacU_sub_fin2, Matrix.mulVec_zero,
    zero_add, Matrix.neg_mulVec, Matrix.one_mulVec]
  intro h
  have h0 := congr_fun h 0
  norm_num at h0

/-- Positive non-vacuity witness for `IsFirstOrderAdjoint` on `Fin 2 → ℝ`. -/
theorem exists_isFirstOrderAdjoint_fin2 :
    ∃ lam : Fin 2 → ℝ,
      IsFirstOrderAdjoint (fun x _ : Fin 2 → ℝ ↦ x 0) (fun x u : Fin 2 → ℝ ↦ x - u) 0 0 lam := by
  refine ⟨-Pi.single 0 1, ?_⟩
  rw [isFirstOrderAdjoint_iff, partialJacX_sub_fin2, partialGradX_proj0_fin2]
  simp

/-- Negative non-tautology witness for `IsFirstOrderAdjoint` on `Fin 2 → ℝ`. -/
theorem exists_not_isFirstOrderAdjoint_fin2 :
    ∃ lam : Fin 2 → ℝ,
      ¬ IsFirstOrderAdjoint (fun x _ : Fin 2 → ℝ ↦ x 0) (fun x u : Fin 2 → ℝ ↦ x - u) 0 0 lam := by
  refine ⟨0, ?_⟩
  rw [isFirstOrderAdjoint_iff, partialJacX_sub_fin2, partialGradX_proj0_fin2]
  intro h
  have h0 := congr_fun h 0
  norm_num [Pi.single_apply] at h0

end Witnesses

end AdjointSensitivity
