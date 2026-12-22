module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Topology.Algebra.Support
public import TauCeti.Analysis.Calculus.CoordinateDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Cartesian Vector Calculus Operators

This module defines the fundamental Cartesian differential operators of vector calculus—coordinate
partial derivatives, divergence, scalar and Banach-valued Laplacian, and componentwise vector
Laplacian—on both `EuclideanSpace ℝ (Fin n)` (in `namespace EuclideanSpace`) and coordinate tuples
`Fin n → ℝ` (in `namespace VectorCalculus`), together with unconditional transport bridges across
`EuclideanSpace.equiv (Fin n) ℝ`.

## Main definitions

* `EuclideanSpace.coordPartialDeriv`: first-order coordinate partial derivative
  `fderiv ℝ f x (EuclideanSpace.single i 1)` for a map `f : EuclideanSpace ℝ (Fin n) → E`.
* `EuclideanSpace.divergence`: divergence `∑ i, (coordPartialDeriv i F x).ofLp i` of a vector field
  on `EuclideanSpace ℝ (Fin n)`.
* `EuclideanSpace.laplacian`: coordinate Laplacian
  `∑ i, coordPartialDeriv i (coordPartialDeriv i f) x` for a map into a real normed space `E`.
* `EuclideanSpace.vecLaplacian`: componentwise vector Laplacian on `EuclideanSpace ℝ (Fin n)`.
* `VectorCalculus.coordPartialDeriv`, `VectorCalculus.gradient`, `VectorCalculus.divergence`,
  `VectorCalculus.laplacian`, `VectorCalculus.vecLaplacian`: coordinate-tuple counterparts on
  `Fin n → ℝ`.

## Main results

* Bridges to `TauCeti.coordinateDeriv`, `gradient`, and `Laplacian.laplacian` (`Δ`).
* Schwarz symmetry of mixed second coordinate partial derivatives (`coordPartialDeriv_comm`).
* Jacobian-trace characterization of divergence (`divergence_eq_linearMap_trace`,
  `divergence_eq_matrix_trace`) and Hessian-trace characterization of the Laplacian
  (`laplacian_eq_sum_iteratedFDeriv`, `laplacian_eq_matrix_trace_hessian`).
* The classical identity `divergence (gradient f) x = laplacian f x` and identification of the
  componentwise vector Laplacian with `laplacian` and `Δ`.
* Unconditional two-way transport bridges between `EuclideanSpace ℝ (Fin n)` and `Fin n → ℝ` for
  all five operators, and concrete non-vacuity computations on `ℝ²`.

All results are proved under the standard Lean axioms.

## References

* Yuhang Wang, Guiyu Cao, Liang Pan, *Multiple-GPU accelerated high-order gas-kinetic scheme for
  direct numerical simulation of compressible turbulence*, arXiv:2207.01173 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped InnerProductSpace Laplacian

namespace EuclideanSpace

private lemma hasCompactSupport_of_local_zero {α β γ : Type*} [TopologicalSpace α]
    [Zero β] [Zero γ] {f : α → β} {g : α → γ} (hf : HasCompactSupport f)
    (hloc : ∀ x, f =ᶠ[𝓝 x] 0 → g x = 0) : HasCompactSupport g := by
  refine hf.mono' fun x hx ↦ ?_
  by_contra hnot
  have hzero : f =ᶠ[𝓝 x] 0 := by
    filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hnot] with y hy
    exact image_eq_zero_of_notMem_tsupport hy
  exact hx (hloc x hzero)

section CoordPartialDeriv

variable {n : ℕ} {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The `i`-th coordinate partial derivative of `f : EuclideanSpace ℝ (Fin n) → E` at `x`,
defined as the Fréchet derivative evaluated along `EuclideanSpace.single i 1`. -/
noncomputable def coordPartialDeriv (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) : E :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- Definitional unfolding of `EuclideanSpace.coordPartialDeriv`. -/
theorem coordPartialDeriv_def (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by rfl

/-- Bridge to `TauCeti.coordinateDeriv` for a singleton index list `[i]`. -/
theorem coordPartialDeriv_eq_coordinateDeriv (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i f x = TauCeti.coordinateDeriv [i] f x := by
  rw [coordPartialDeriv_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

/-- `coordPartialDeriv i f x` is the Fréchet derivative evaluated at `EuclideanSpace.basisFun`. -/
theorem coordPartialDeriv_eq_fderiv_basisFun (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i f x = fderiv ℝ f x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [coordPartialDeriv_def, EuclideanSpace.basisFun_apply]

/-- For a scalar function `f`, the `i`-th partial derivative equals the inner product of
`gradient f x` with the `i`-th standard basis vector. -/
theorem coordPartialDeriv_eq_inner_gradient (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i f x = ⟪gradient f x, EuclideanSpace.single i 1⟫_ℝ := by
  rw [coordPartialDeriv_def, inner_gradient_left]

/-- The `i`-th coordinate of `gradient f x` equals `coordPartialDeriv i f x`. -/
theorem ofLp_gradient_eq_coordPartialDeriv (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (gradient f x).ofLp i = coordPartialDeriv i f x := by
  rw [coordPartialDeriv_eq_inner_gradient, ← EuclideanSpace.basisFun_apply,
    real_inner_comm, EuclideanSpace.basisFun_inner]

/-- For a function differentiable at `x`, `coordPartialDeriv i f x` equals the one-variable
derivative along the coordinate line `t ↦ x + t • EuclideanSpace.single i 1` at `t = 0`. -/
theorem coordPartialDeriv_eq_deriv_line {i : Fin n} {f : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) :
    coordPartialDeriv i f x = deriv (fun t : ℝ ↦ f (x + t • EuclideanSpace.single i 1)) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add x
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • EuclideanSpace.single i 1) := by
    simpa using hf.hasFDerivAt
  rw [coordPartialDeriv_def]
  exact (hf0.comp_hasDerivAt 0 hline).deriv.symm

@[simp, grind =]
theorem coordPartialDeriv_zero (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i (0 : EuclideanSpace ℝ (Fin n) → E) x = 0 := by
  rw [coordPartialDeriv_def]; simp

@[simp]
theorem coordPartialDeriv_const (i : Fin n) (c : E) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  rw [coordPartialDeriv_def, fderiv_fun_const]; simp

theorem coordPartialDeriv_neg (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i (fun y ↦ -f y) x = -coordPartialDeriv i f x := by
  rw [coordPartialDeriv_def, coordPartialDeriv_def, fderiv_fun_neg]; simp

theorem coordPartialDeriv_const_smul (i : Fin n) (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i (fun y ↦ c • f y) x = c • coordPartialDeriv i f x := by
  change fderiv ℝ (c • f) x (EuclideanSpace.single i 1) = c • coordPartialDeriv i f x
  rw [fderiv_const_smul_field, coordPartialDeriv_def]; rfl

theorem coordPartialDeriv_add {i : Fin n} {f g : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartialDeriv i (fun y ↦ f y + g y) x =
      coordPartialDeriv i f x + coordPartialDeriv i g x := by
  simp [coordPartialDeriv_def, fderiv_fun_add hf hg]

theorem coordPartialDeriv_sub {i : Fin n} {f g : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartialDeriv i (fun y ↦ f y - g y) x =
      coordPartialDeriv i f x - coordPartialDeriv i g x := by
  simp [coordPartialDeriv_def, fderiv_fun_sub hf hg]

theorem coordPartialDeriv_sum {ι : Type*} {s : Finset ι} {i : Fin n}
    {f : ι → EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) :
    coordPartialDeriv i (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, coordPartialDeriv i (f k) x := by
  rw [coordPartialDeriv_def, fderiv_fun_sum hf]; simp [coordPartialDeriv_def]

theorem coordPartialDeriv_mul {i : Fin n} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartialDeriv i (fun y ↦ f y * g y) x =
      coordPartialDeriv i f x * g x + f x * coordPartialDeriv i g x := by
  simp [coordPartialDeriv_def, fderiv_fun_mul hf hg, mul_comm, add_comm]

theorem coordPartialDeriv_smul {i : Fin n} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {G : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hφ : DifferentiableAt ℝ φ x) (hG : DifferentiableAt ℝ G x) :
    coordPartialDeriv i (fun y ↦ φ y • G y) x =
      coordPartialDeriv i φ x • G x + φ x • coordPartialDeriv i G x := by
  simp [coordPartialDeriv_def, fderiv_fun_smul hφ hG, add_comm]

theorem coordPartialDeriv_comp_continuousLinearMap {i : Fin n} (L : E →L[ℝ] F)
    {f : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ f x) :
    coordPartialDeriv i (L ∘ f) x = L (coordPartialDeriv i f x) := by
  rw [coordPartialDeriv_def, coordPartialDeriv_def, fderiv_comp x L.differentiableAt hf, L.fderiv]
  rfl

theorem coordPartialDeriv_congr_of_eventuallyEq {i : Fin n} {f g : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (h : f =ᶠ[𝓝 x] g) :
    coordPartialDeriv i f x = coordPartialDeriv i g x := by
  rw [coordPartialDeriv_def, coordPartialDeriv_def, h.fderiv_eq]

@[simp]
theorem coordPartialDeriv_coord (i j : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j) x =
      if j = i then 1 else 0 := by
  rw [coordPartialDeriv_def]
  change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) j) x (EuclideanSpace.single i 1) = _
  rw [(EuclideanSpace.proj (𝕜 := ℝ) j).fderiv]
  exact PiLp.single_apply 2 ℝ i 1 j

@[simp, grind =]
theorem coordPartialDeriv_id (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    coordPartialDeriv i (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x =
      EuclideanSpace.single i 1 := by
  rw [coordPartialDeriv_def, fderiv_id]; rfl

/-- `ContDiff` closure of `coordPartialDeriv`: differentiating once drops smoothness by one. -/
theorem ContDiff.coordPartialDeriv {m k : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : ContDiff ℝ m f) (hk : k + 1 ≤ m) (i : Fin n) :
    ContDiff ℝ k (EuclideanSpace.coordPartialDeriv i f) := by
  have heq : EuclideanSpace.coordPartialDeriv i f =
      fun x ↦ ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i 1) (fderiv ℝ f x) := by
    ext x; exact coordPartialDeriv_def i f x
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i 1)).contDiff.comp
    (hf.fderiv_right hk)

/-- `ContDiffAt` closure of `coordPartialDeriv`. -/
theorem ContDiffAt.coordPartialDeriv {m k : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ m f x) (hk : k + 1 ≤ m) (i : Fin n) :
    ContDiffAt ℝ k (EuclideanSpace.coordPartialDeriv i f) x := by
  have heq : EuclideanSpace.coordPartialDeriv i f =
      fun y ↦ ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i 1) (fderiv ℝ f y) := by
    ext y; exact coordPartialDeriv_def i f y
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single i 1)).contDiff.contDiffAt.comp x
    (hf.fderiv_right hk)

/-- A `C¹` function has continuous coordinate partial derivatives. -/
theorem ContDiff.continuous_coordPartialDeriv {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : ContDiff ℝ 1 f) (i : Fin n) : Continuous (EuclideanSpace.coordPartialDeriv i f) :=
  (ContDiff.coordPartialDeriv hf (k := 0) (by norm_num) i).continuous

/-- Compact support is preserved by coordinate partial differentiation. -/
theorem HasCompactSupport.coordPartialDeriv {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : HasCompactSupport f) (i : Fin n) :
    HasCompactSupport (EuclideanSpace.coordPartialDeriv i f) :=
  hasCompactSupport_of_local_zero hf fun _ hz ↦ by
    rw [coordPartialDeriv_congr_of_eventuallyEq hz, coordPartialDeriv_zero]

private lemma coordPartialDeriv_coordPartialDeriv_eq_fderiv_fderiv
    {f : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (fderiv ℝ f) x) (i j : Fin n) :
    coordPartialDeriv i (coordPartialDeriv j f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  have heq : coordPartialDeriv j f =
      (ContinuousLinearMap.apply ℝ E (EuclideanSpace.single j 1)) ∘ fderiv ℝ f := by
    ext y; exact coordPartialDeriv_def j f y
  rw [heq, coordPartialDeriv_comp_continuousLinearMap _ hf, coordPartialDeriv_def]; rfl

/-- Schwarz symmetry of mixed second coordinate partial derivatives for `C²` maps at `x`. -/
theorem coordPartialDeriv_comm {f : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    coordPartialDeriv i (coordPartialDeriv j f) x =
      coordPartialDeriv j (coordPartialDeriv i f) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [coordPartialDeriv_coordPartialDeriv_eq_fderiv_fderiv hdiff i j,
    coordPartialDeriv_coordPartialDeriv_eq_fderiv_fderiv hdiff j i]
  exact (hf.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end CoordPartialDeriv

section Divergence

variable {n : ℕ}

/-- The divergence of a vector field `F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at
`x`, defined as the sum of the diagonal coordinate partial derivatives. -/
noncomputable def divergence (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (coordPartialDeriv i F x).ofLp i

/-- Definitional unfolding of `EuclideanSpace.divergence`. -/
theorem divergence_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    divergence F x = ∑ i : Fin n, (coordPartialDeriv i F x).ofLp i := by rfl

/-- When `F` is differentiable at `x`, `divergence F x` equals the sum of the partial derivatives
of its scalar component functions. -/
theorem divergence_eq_sum_coordPartialDeriv_comp
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : DifferentiableAt ℝ F x) :
    divergence F x = ∑ i : Fin n, coordPartialDeriv i (fun y ↦ (F y).ofLp i) x := by
  rw [divergence_def]
  exact Finset.sum_congr rfl fun i _ ↦
    (coordPartialDeriv_comp_continuousLinearMap (EuclideanSpace.proj (𝕜 := ℝ) i) hF).symm

/-- Inner-product expression for the divergence in terms of `fderiv ℝ F x`. -/
theorem divergence_eq_sum_inner_fderiv
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    divergence F x =
      ∑ i : Fin n, ⟪fderiv ℝ F x (EuclideanSpace.single i 1), EuclideanSpace.single i 1⟫_ℝ := by
  rw [divergence_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordPartialDeriv_def, ← EuclideanSpace.basisFun_apply, real_inner_comm,
    EuclideanSpace.basisFun_inner]

/-- Jacobian-trace characterization of divergence: `divergence F x` equals the basis-independent
linear-map trace of `fderiv ℝ F x`. -/
theorem divergence_eq_linearMap_trace
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    divergence F x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ F x).toLinearMap := by
  rw [LinearMap.trace_eq_sum_inner (fderiv ℝ F x).toLinearMap
    (EuclideanSpace.basisFun (Fin n) ℝ), divergence_eq_sum_inner_fderiv]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [EuclideanSpace.basisFun_apply, real_inner_comm]; rfl

/-- Explicit matrix-trace characterization of divergence via the coordinate Jacobian matrix. -/
theorem divergence_eq_matrix_trace
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    divergence F x =
      Matrix.trace (Matrix.of fun i j : Fin n ↦ (coordPartialDeriv j F x).ofLp i) := by
  rw [divergence_def, Matrix.trace]; simp

/-- Matrix-trace characterization of divergence via `LinearMap.toMatrix` in the standard basis. -/
theorem divergence_eq_matrix_trace_toMatrix
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    divergence F x =
      Matrix.trace
        (LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin n) ℝ).toBasis (fderiv ℝ F x).toLinearMap) := by
  rw [divergence_eq_linearMap_trace,
    LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]

@[simp, grind =]
theorem divergence_zero (x : EuclideanSpace ℝ (Fin n)) :
    divergence (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 := by
  simp [divergence_def]

@[simp]
theorem divergence_const (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    divergence (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  simp [divergence_def]

theorem divergence_neg (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : divergence (fun y ↦ -F y) x = -divergence F x := by
  simp [divergence_def, coordPartialDeriv_neg]

theorem divergence_const_smul (c : ℝ) (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : divergence (fun y ↦ c • F y) x = c * divergence F x := by
  simp [divergence_def, coordPartialDeriv_const_smul, Finset.mul_sum]

theorem divergence_add {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y + G y) x = divergence F x + divergence G x := by
  simp [divergence_def, coordPartialDeriv_add hF hG, Finset.sum_add_distrib]

theorem divergence_sub {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y - G y) x = divergence F x - divergence G x := by
  simp [divergence_def, coordPartialDeriv_sub hF hG, Finset.sum_sub_distrib]

theorem divergence_sum {ι : Type*} {s : Finset ι}
    {F : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ∀ k ∈ s, DifferentiableAt ℝ (F k) x) :
    divergence (fun y ↦ ∑ k ∈ s, F k y) x = ∑ k ∈ s, divergence (F k) x := by
  simp only [divergence_def, coordPartialDeriv_sum hF, WithLp.ofLp_sum, Finset.sum_apply]
  exact Finset.sum_comm

@[simp, grind =]
theorem divergence_id (x : EuclideanSpace ℝ (Fin n)) :
    divergence (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = (n : ℝ) := by
  simp [divergence_def]

theorem divergence_congr_of_eventuallyEq
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (h : F =ᶠ[𝓝 x] G) : divergence F x = divergence G x := by
  rw [divergence_def, divergence_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coordPartialDeriv_congr_of_eventuallyEq h]

/-- `ContDiff` closure of `divergence`. -/
theorem ContDiff.divergence {m k : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : ContDiff ℝ m F) (hk : k + 1 ≤ m) : ContDiff ℝ k (EuclideanSpace.divergence F) := by
  have heq : EuclideanSpace.divergence F = fun x ↦ ∑ i : Fin n,
      (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.coordPartialDeriv i F x) := by
    ext x; exact divergence_def F x
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp (ContDiff.coordPartialDeriv hF hk i)

/-- `ContDiffAt` closure of `divergence`. -/
theorem ContDiffAt.divergence {m k : WithTop ℕ∞}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ m F x) (hk : k + 1 ≤ m) :
    ContDiffAt ℝ k (EuclideanSpace.divergence F) x := by
  have heq : EuclideanSpace.divergence F = fun y ↦ ∑ i : Fin n,
      (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.coordPartialDeriv i F y) := by
    ext y; exact divergence_def F y
  rw [heq]
  exact ContDiffAt.sum fun i _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffAt.comp x
      (ContDiffAt.coordPartialDeriv hF hk i)

/-- Compact support is preserved by `divergence`. -/
theorem HasCompactSupport.divergence {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hF : HasCompactSupport F) : HasCompactSupport (EuclideanSpace.divergence F) :=
  hasCompactSupport_of_local_zero hF fun _ hz ↦ by
    rw [divergence_congr_of_eventuallyEq hz, divergence_zero]

end Divergence

section Laplacian

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate Laplacian of `f : EuclideanSpace ℝ (Fin n) → E` at `x`, defined as the sum of
pure second coordinate partial derivatives. -/
noncomputable def laplacian (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) : E :=
  ∑ i : Fin n, coordPartialDeriv i (coordPartialDeriv i f) x

/-- Definitional unfolding of `EuclideanSpace.laplacian`. -/
theorem laplacian_def (f : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    laplacian f x = ∑ i : Fin n, coordPartialDeriv i (coordPartialDeriv i f) x := by rfl

/-- Bridge to the canonical inner-product-space Laplacian `Δ` under second-order
differentiability of `fderiv ℝ f` at `x`. -/
theorem laplacian_eq_innerProductSpace_laplacian {f : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    laplacian f x = Δ f x := by
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin n) ℝ) hf,
    laplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h : coordPartialDeriv i f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) := by
    ext y; exact coordPartialDeriv_def i f y
  rw [coordPartialDeriv_def, h, EuclideanSpace.basisFun_apply]

/-- Bridge to `Δ` for `C²` functions at `x`. -/
theorem laplacian_eq_innerProductSpace_laplacian_of_contDiffAt {f : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) : laplacian f x = Δ f x :=
  laplacian_eq_innerProductSpace_laplacian
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

/-- Hessian-trace characterization via `iteratedFDeriv ℝ 2`. -/
theorem laplacian_eq_sum_iteratedFDeriv {f : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ (fderiv ℝ f) x) :
    laplacian f x =
      ∑ i : Fin n,
        iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  rw [laplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [coordPartialDeriv_coordPartialDeriv_eq_fderiv_fderiv hf i i, iteratedFDeriv_two_apply]
  simp

/-- Matrix-trace characterization of the coordinate Laplacian as the trace of the coordinate
Hessian matrix. -/
theorem laplacian_eq_matrix_trace_hessian (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    laplacian f x =
      Matrix.trace (Matrix.of fun i j : Fin n ↦
        coordPartialDeriv i (coordPartialDeriv j f) x) := by
  rw [laplacian_def, Matrix.trace]; simp

/-- The classical identity `div (grad f) = Δ f` under differentiability of `gradient f` at `x`. -/
theorem divergence_gradient {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (gradient f) x) : divergence (gradient f) x = laplacian f x := by
  rw [divergence_eq_sum_coordPartialDeriv_comp hf, laplacian_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    congr 1; ext y; exact ofLp_gradient_eq_coordPartialDeriv i f y

/-- The classical identity `div (grad f) = Δ f` for `C²` scalar functions at `x`. -/
theorem divergence_gradient_of_contDiffAt {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f x) :
    divergence (gradient f) x = laplacian f x :=
  divergence_gradient ((hf.gradient_right (m := 1) (by norm_num)).differentiableAt (by norm_num))

@[simp, grind =]
theorem laplacian_zero (x : EuclideanSpace ℝ (Fin n)) :
    laplacian (0 : EuclideanSpace ℝ (Fin n) → E) x = 0 := by
  have h0 : ∀ i : Fin n, coordPartialDeriv i (0 : EuclideanSpace ℝ (Fin n) → E) = 0 := fun i ↦ by
    ext y; exact coordPartialDeriv_zero i y
  simp [laplacian_def, h0]

@[simp]
theorem laplacian_const (c : E) (x : EuclideanSpace ℝ (Fin n)) :
    laplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  have hc : ∀ i : Fin n, coordPartialDeriv i (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) = 0 :=
    fun i ↦ by ext y; exact coordPartialDeriv_const i c y
  simp [laplacian_def, hc]

theorem laplacian_neg (f : EuclideanSpace ℝ (Fin n) → E) (x : EuclideanSpace ℝ (Fin n)) :
    laplacian (fun y ↦ -f y) x = -laplacian f x := by
  rw [laplacian_def, laplacian_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : coordPartialDeriv i (fun y ↦ -f y) = fun y ↦ -coordPartialDeriv i f y := by
    ext y; exact coordPartialDeriv_neg i f y
  rw [hneg, coordPartialDeriv_neg]

theorem laplacian_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : EuclideanSpace ℝ (Fin n)) : laplacian (fun y ↦ c • f y) x = c • laplacian f x := by
  rw [laplacian_def, laplacian_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsmul : coordPartialDeriv i (fun y ↦ c • f y) = fun y ↦ c • coordPartialDeriv i f y := by
    ext y; exact coordPartialDeriv_const_smul i c f y
  rw [hsmul, coordPartialDeriv_const_smul]

theorem laplacian_add {f g : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y ↦ f y + g y) x = laplacian f x + laplacian g x := by
  rw [laplacian_eq_innerProductSpace_laplacian_of_contDiffAt (hf.add hg),
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hf,
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hg]
  exact hf.laplacian_add hg

theorem laplacian_sub {f g : EuclideanSpace ℝ (Fin n) → E} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y ↦ f y - g y) x = laplacian f x - laplacian g x := by
  rw [laplacian_eq_innerProductSpace_laplacian_of_contDiffAt (hf.sub hg),
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hf,
    laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hg]
  exact hf.laplacian_sub hg

theorem laplacian_sum {ι : Type*} {s : Finset ι} {f : ι → EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) x) :
    laplacian (fun y ↦ ∑ k ∈ s, f k y) x = ∑ k ∈ s, laplacian (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact laplacian_zero x
  | @insert a s ha ih =>
    have hs2 : ∀ k ∈ s, ContDiffAt ℝ 2 (f k) x := fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
    have hfun : (fun y ↦ ∑ k ∈ insert a s, f k y) = fun y ↦ f a y + ∑ k ∈ s, f k y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun, laplacian_add (hf a (Finset.mem_insert_self a s)) (ContDiffAt.sum hs2),
      ih hs2, Finset.sum_insert ha]

theorem laplacian_congr_of_eventuallyEq {f g : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (h : f =ᶠ[𝓝 x] g) : laplacian f x = laplacian g x := by
  rw [laplacian_def, laplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ coordPartialDeriv_congr_of_eventuallyEq ?_
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  rw [coordPartialDeriv_def, coordPartialDeriv_def, hy]

/-- `ContDiff` closure of `laplacian`: applying the Laplacian drops smoothness by two. -/
theorem ContDiff.laplacian {m k : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → E}
    (hf : ContDiff ℝ m f) (hk : k + 2 ≤ m) : ContDiff ℝ k (EuclideanSpace.laplacian f) := by
  have heq : EuclideanSpace.laplacian f = fun x ↦ ∑ i : Fin n,
      EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i f) x := by
    ext x; exact laplacian_def f x
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.coordPartialDeriv
    (ContDiff.coordPartialDeriv hf (by simpa [add_assoc, one_add_one_eq_two] using hk) i) le_rfl i

/-- `ContDiffAt` closure of `laplacian`. -/
theorem ContDiffAt.laplacian {m k : WithTop ℕ∞} {f : EuclideanSpace ℝ (Fin n) → E}
    {x : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ m f x) (hk : k + 2 ≤ m) :
    ContDiffAt ℝ k (EuclideanSpace.laplacian f) x := by
  have heq : EuclideanSpace.laplacian f = fun y ↦ ∑ i : Fin n,
      EuclideanSpace.coordPartialDeriv i (EuclideanSpace.coordPartialDeriv i f) y := by
    ext y; exact laplacian_def f y
  rw [heq]
  exact ContDiffAt.sum fun i _ ↦ ContDiffAt.coordPartialDeriv
    (ContDiffAt.coordPartialDeriv hf (by simpa [add_assoc, one_add_one_eq_two] using hk) i) le_rfl i

/-- Compact support is preserved by `laplacian`. -/
theorem HasCompactSupport.laplacian {f : EuclideanSpace ℝ (Fin n) → E} (hf : HasCompactSupport f) :
    HasCompactSupport (EuclideanSpace.laplacian f) :=
  hasCompactSupport_of_local_zero hf fun _ hz ↦ by
    rw [laplacian_congr_of_eventuallyEq hz, laplacian_zero]

end Laplacian

section VecLaplacian

variable {n : ℕ}

/-- The componentwise vector Laplacian of a vector field
`F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` at `x`. -/
noncomputable def vecLaplacian (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun j ↦ laplacian (fun y ↦ (F y).ofLp j) x

/-- Definitional unfolding of `EuclideanSpace.vecLaplacian`. -/
theorem vecLaplacian_def (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    vecLaplacian F x = WithLp.toLp 2 fun j ↦ laplacian (fun y ↦ (F y).ofLp j) x := by rfl

@[simp, grind =]
theorem ofLp_vecLaplacian (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (vecLaplacian F x).ofLp j = laplacian (fun y ↦ (F y).ofLp j) x := by rfl

/-- For a `C²` vector field at `x`, the componentwise vector Laplacian agrees with the
Banach-valued coordinate Laplacian `laplacian F x`. -/
theorem vecLaplacian_eq_laplacian {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) :
    vecLaplacian F x = laplacian F x := by
  ext j
  rw [ofLp_vecLaplacian, laplacian_def, laplacian_def]
  simp only [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp_ev : coordPartialDeriv i (fun y ↦ (F y).ofLp j) =ᶠ[𝓝 x]
      fun y ↦ (coordPartialDeriv i F y).ofLp j := by
    filter_upwards [(hF.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)] with y hy
    exact coordPartialDeriv_comp_continuousLinearMap (EuclideanSpace.proj (𝕜 := ℝ) j)
      (hy.differentiableAt (by norm_num))
  rw [coordPartialDeriv_congr_of_eventuallyEq hcomp_ev]
  exact coordPartialDeriv_comp_continuousLinearMap (EuclideanSpace.proj (𝕜 := ℝ) j)
    ((ContDiffAt.coordPartialDeriv hF (k := 1) (by norm_num) i).differentiableAt (by norm_num))

/-- For a `C²` vector field at `x`, `vecLaplacian F x` agrees with the canonical
inner-product-space Laplacian `Δ F x`. -/
theorem vecLaplacian_eq_innerProductSpace_laplacian
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hF : ContDiffAt ℝ 2 F x) : vecLaplacian F x = Δ F x := by
  rw [vecLaplacian_eq_laplacian hF, laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hF]

@[simp, grind =]
theorem vecLaplacian_zero (x : EuclideanSpace ℝ (Fin n)) :
    vecLaplacian (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) x = 0 := by
  ext j; simp [ofLp_vecLaplacian]

@[simp]
theorem vecLaplacian_const (c : EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    vecLaplacian (fun _ : EuclideanSpace ℝ (Fin n) ↦ c) x = 0 := by
  ext j; simp [ofLp_vecLaplacian]

theorem vecLaplacian_neg (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : vecLaplacian (fun y ↦ -F y) x = -vecLaplacian F x := by
  ext j; simpa [ofLp_vecLaplacian] using laplacian_neg (fun y ↦ (F y).ofLp j) x

theorem vecLaplacian_const_smul (c : ℝ)
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    vecLaplacian (fun y ↦ c • F y) x = c • vecLaplacian F x := by
  ext j; simpa [ofLp_vecLaplacian] using laplacian_const_smul c (fun y ↦ (F y).ofLp j) x

theorem vecLaplacian_add {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    vecLaplacian (fun y ↦ F y + G y) x = vecLaplacian F x + vecLaplacian G x := by
  ext j
  have hFj : ContDiffAt ℝ 2 (fun y ↦ (F y).ofLp j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hF
  have hGj : ContDiffAt ℝ 2 (fun y ↦ (G y).ofLp j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hG
  simpa [ofLp_vecLaplacian] using laplacian_add hFj hGj

theorem vecLaplacian_sub {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    vecLaplacian (fun y ↦ F y - G y) x = vecLaplacian F x - vecLaplacian G x := by
  ext j
  have hFj : ContDiffAt ℝ 2 (fun y ↦ (F y).ofLp j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hF
  have hGj : ContDiffAt ℝ 2 (fun y ↦ (G y).ofLp j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contDiffAt.comp x hG
  simpa [ofLp_vecLaplacian] using laplacian_sub hFj hGj

end VecLaplacian

end EuclideanSpace

namespace VectorCalculus

section Definitions

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `i`-th coordinate partial derivative of `f : (Fin n → ℝ) → E` at `x`. -/
noncomputable def coordPartialDeriv (i : Fin n) (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) : E :=
  fderiv ℝ f x (Pi.single i 1)

/-- Definitional unfolding of `VectorCalculus.coordPartialDeriv`. -/
theorem coordPartialDeriv_def (i : Fin n) (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) :
    coordPartialDeriv i f x = fderiv ℝ f x (Pi.single i 1) := by rfl

/-- The Cartesian gradient of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def gradient (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ coordPartialDeriv i f x

/-- Definitional unfolding of `VectorCalculus.gradient`. -/
theorem gradient_def (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gradient f x = fun i ↦ coordPartialDeriv i f x := by rfl

@[simp, grind =]
theorem gradient_apply (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    gradient f x i = coordPartialDeriv i f x := by rfl

/-- The divergence of a vector field `F : (Fin n → ℝ) → (Fin n → ℝ)` at `x`. -/
noncomputable def divergence (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, coordPartialDeriv i F x i

/-- Definitional unfolding of `VectorCalculus.divergence`. -/
theorem divergence_def (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    divergence F x = ∑ i : Fin n, coordPartialDeriv i F x i := by rfl

/-- The Cartesian Laplacian of `f : (Fin n → ℝ) → E` at `x`. -/
noncomputable def laplacian (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) : E :=
  ∑ i : Fin n, coordPartialDeriv i (coordPartialDeriv i f) x

/-- Definitional unfolding of `VectorCalculus.laplacian`. -/
theorem laplacian_def (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) :
    laplacian f x = ∑ i : Fin n, coordPartialDeriv i (coordPartialDeriv i f) x := by rfl

/-- The componentwise vector Laplacian of `F : (Fin n → ℝ) → (Fin n → ℝ)` at `x`. -/
noncomputable def vecLaplacian (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun j ↦ laplacian (fun y ↦ F y j) x

/-- Definitional unfolding of `VectorCalculus.vecLaplacian`. -/
theorem vecLaplacian_def (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    vecLaplacian F x = fun j ↦ laplacian (fun y ↦ F y j) x := by rfl

@[simp, grind =]
theorem vecLaplacian_apply (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) (j : Fin n) :
    vecLaplacian F x j = laplacian (fun y ↦ F y j) x := by rfl

end Definitions

section Transport

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma equiv_single (i : Fin n) :
    (EuclideanSpace.equiv (Fin n) ℝ) (EuclideanSpace.single i 1) = Pi.single i (1 : ℝ) := by
  ext j; simp [PiLp.single_apply, Pi.single_apply]

/-- Unconditional transport of `coordPartialDeriv` along `WithLp.ofLp`. -/
@[simp]
theorem coordPartialDeriv_comp_ofLp (i : Fin n) (f : (Fin n → ℝ) → E)
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.coordPartialDeriv i (fun y ↦ f y.ofLp) x = coordPartialDeriv i f x.ofLp := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp) = f ∘ e := rfl
  rw [EuclideanSpace.coordPartialDeriv_def, hcomp, e.comp_right_fderiv, coordPartialDeriv_def]
  simp [e, equiv_single]; rfl

/-- Unconditional transport of `coordPartialDeriv` along `WithLp.toLp 2`. -/
@[simp]
theorem coordPartialDeriv_comp_toLp (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → E)
    (x : Fin n → ℝ) :
    coordPartialDeriv i (fun y ↦ f (WithLp.toLp 2 y)) x =
      EuclideanSpace.coordPartialDeriv i f (WithLp.toLp 2 x) := by
  let e : (Fin n → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm
  have hcomp : (fun y : Fin n → ℝ ↦ f (WithLp.toLp 2 y)) = f ∘ e := rfl
  rw [coordPartialDeriv_def, hcomp, e.comp_right_fderiv, EuclideanSpace.coordPartialDeriv_def]
  simp [e]

private lemma coordPartialDeriv_toLp_comp_ofLp (i : Fin n) (F : (Fin n → ℝ) → (Fin n → ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.coordPartialDeriv i (fun y ↦ WithLp.toLp 2 (F y.ofLp)) x =
      WithLp.toLp 2 (coordPartialDeriv i F x.ofLp) := by
  let e : EuclideanSpace ℝ (Fin n) ≃L[ℝ] (Fin n → ℝ) := EuclideanSpace.equiv (Fin n) ℝ
  have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (F y.ofLp)) =
      e.symm ∘ (fun y : EuclideanSpace ℝ (Fin n) ↦ F y.ofLp) := rfl
  rw [EuclideanSpace.coordPartialDeriv_def, hcomp, e.symm.comp_fderiv]
  change e.symm (EuclideanSpace.coordPartialDeriv i (fun y ↦ F y.ofLp) x) = _
  rw [coordPartialDeriv_comp_ofLp]; rfl

/-- Unconditional transport of `gradient` along `WithLp.ofLp`. -/
theorem gradient_comp_ofLp (f : (Fin n → ℝ) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (_root_.gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp) x).ofLp =
      gradient f x.ofLp := by
  ext i
  rw [EuclideanSpace.ofLp_gradient_eq_coordPartialDeriv, coordPartialDeriv_comp_ofLp,
    gradient_apply]

/-- Unconditional transport of `gradient` along `WithLp.toLp 2`. -/
@[simp]
theorem gradient_comp_toLp (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : Fin n → ℝ) :
    gradient (fun y ↦ f (WithLp.toLp 2 y)) x = (_root_.gradient f (WithLp.toLp 2 x)).ofLp := by
  ext i
  rw [gradient_apply, coordPartialDeriv_comp_toLp,
    EuclideanSpace.ofLp_gradient_eq_coordPartialDeriv]

/-- Unconditional transport of `divergence` along `WithLp.ofLp`. -/
@[simp]
theorem divergence_comp_ofLp (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.divergence (fun y ↦ WithLp.toLp 2 (F y.ofLp)) x = divergence F x.ofLp := by
  rw [EuclideanSpace.divergence_def, divergence_def]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [coordPartialDeriv_toLp_comp_ofLp]

/-- Unconditional transport of `divergence` along `WithLp.toLp 2`. -/
@[simp]
theorem divergence_comp_toLp (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℝ) :
    divergence (fun y ↦ (F (WithLp.toLp 2 y)).ofLp) x =
      EuclideanSpace.divergence F (WithLp.toLp 2 x) := by
  have h := divergence_comp_ofLp (fun y ↦ (F (WithLp.toLp 2 y)).ofLp) (WithLp.toLp 2 x)
  simpa using h.symm

/-- Unconditional transport of `laplacian` along `WithLp.ofLp`. -/
@[simp]
theorem laplacian_comp_ofLp (f : (Fin n → ℝ) → E) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.laplacian (fun y ↦ f y.ofLp) x = laplacian f x.ofLp := by
  rw [EuclideanSpace.laplacian_def, laplacian_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner : EuclideanSpace.coordPartialDeriv i (fun y ↦ f y.ofLp) =
      fun y ↦ coordPartialDeriv i f y.ofLp := by ext y; exact coordPartialDeriv_comp_ofLp i f y
  rw [hinner, coordPartialDeriv_comp_ofLp]

/-- Unconditional transport of `laplacian` along `WithLp.toLp 2`. -/
@[simp]
theorem laplacian_comp_toLp (f : EuclideanSpace ℝ (Fin n) → E) (x : Fin n → ℝ) :
    laplacian (fun y ↦ f (WithLp.toLp 2 y)) x = EuclideanSpace.laplacian f (WithLp.toLp 2 x) := by
  have h := laplacian_comp_ofLp (fun y ↦ f (WithLp.toLp 2 y)) (WithLp.toLp 2 x)
  simpa using h.symm

/-- Unconditional transport of `vecLaplacian` along `WithLp.ofLp`. -/
theorem vecLaplacian_comp_ofLp (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    (EuclideanSpace.vecLaplacian (fun y ↦ WithLp.toLp 2 (F y.ofLp)) x).ofLp =
      vecLaplacian F x.ofLp := by
  ext j
  rw [EuclideanSpace.ofLp_vecLaplacian, vecLaplacian_apply]
  exact laplacian_comp_ofLp (fun y ↦ F y j) x

/-- Unconditional transport of `vecLaplacian` along `WithLp.toLp 2`. -/
@[simp]
theorem vecLaplacian_comp_toLp (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : Fin n → ℝ) :
    vecLaplacian (fun y ↦ (F (WithLp.toLp 2 y)).ofLp) x =
      (EuclideanSpace.vecLaplacian F (WithLp.toLp 2 x)).ofLp := by
  ext j
  rw [vecLaplacian_apply, EuclideanSpace.ofLp_vecLaplacian]
  exact laplacian_comp_toLp (fun y ↦ (F y).ofLp j) x

end Transport

section Properties

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

@[simp, grind =]
theorem coordPartialDeriv_zero (i : Fin n) (x : Fin n → ℝ) :
    coordPartialDeriv i (0 : (Fin n → ℝ) → E) x = 0 := by
  rw [coordPartialDeriv_def]; simp

@[simp]
theorem coordPartialDeriv_const (i : Fin n) (c : E) (x : Fin n → ℝ) :
    coordPartialDeriv i (fun _ : Fin n → ℝ ↦ c) x = 0 := by
  rw [coordPartialDeriv_def, fderiv_fun_const]; simp

theorem coordPartialDeriv_neg (i : Fin n) (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) :
    coordPartialDeriv i (fun y ↦ -f y) x = -coordPartialDeriv i f x := by
  rw [coordPartialDeriv_def, coordPartialDeriv_def, fderiv_fun_neg]; simp

theorem coordPartialDeriv_const_smul (i : Fin n) (c : ℝ) (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) :
    coordPartialDeriv i (fun y ↦ c • f y) x = c • coordPartialDeriv i f x := by
  change fderiv ℝ (c • f) x (Pi.single i 1) = c • coordPartialDeriv i f x
  rw [fderiv_const_smul_field, coordPartialDeriv_def]; rfl

theorem coordPartialDeriv_add {i : Fin n} {f g : (Fin n → ℝ) → E} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartialDeriv i (fun y ↦ f y + g y) x = coordPartialDeriv i f x + coordPartialDeriv i g x :=
  by simp [coordPartialDeriv_def, fderiv_fun_add hf hg]

theorem coordPartialDeriv_sub {i : Fin n} {f g : (Fin n → ℝ) → E} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    coordPartialDeriv i (fun y ↦ f y - g y) x = coordPartialDeriv i f x - coordPartialDeriv i g x :=
  by simp [coordPartialDeriv_def, fderiv_fun_sub hf hg]

/-- `ContDiff` closure of `VectorCalculus.coordPartialDeriv`. -/
theorem ContDiff.coordPartialDeriv {m k : WithTop ℕ∞} {f : (Fin n → ℝ) → E}
    (hf : ContDiff ℝ m f) (hk : k + 1 ≤ m) (i : Fin n) :
    ContDiff ℝ k (VectorCalculus.coordPartialDeriv i f) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have heq : VectorCalculus.coordPartialDeriv i f =
      (EuclideanSpace.coordPartialDeriv i (fun y ↦ f y.ofLp)) ∘ e.symm := by ext x; simp [e]
  rw [heq]
  exact (EuclideanSpace.ContDiff.coordPartialDeriv (hf.comp e.contDiff) hk i).comp e.symm.contDiff

/-- Schwarz symmetry for `VectorCalculus.coordPartialDeriv` on `Fin n → ℝ`. -/
theorem coordPartialDeriv_comm {f : (Fin n → ℝ) → E} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin n) :
    coordPartialDeriv i (coordPartialDeriv j f) x =
      coordPartialDeriv j (coordPartialDeriv i f) x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have h := EuclideanSpace.coordPartialDeriv_comm
    (hf.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt) i j
  have h1 : ∀ k, EuclideanSpace.coordPartialDeriv k (f ∘ e) =
      fun y ↦ coordPartialDeriv k f y.ofLp := fun k ↦ by
    ext y; exact coordPartialDeriv_comp_ofLp k f y
  rw [h1 j, h1 i] at h
  simpa using h

@[simp, grind =]
theorem gradient_zero (x : Fin n → ℝ) : gradient (0 : (Fin n → ℝ) → ℝ) x = 0 := by
  ext i; exact coordPartialDeriv_zero i x

@[simp]
theorem gradient_const (c : ℝ) (x : Fin n → ℝ) : gradient (fun _ : Fin n → ℝ ↦ c) x = 0 := by
  ext i; exact coordPartialDeriv_const i c x

theorem gradient_neg (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gradient (fun y ↦ -f y) x = -gradient f x := by ext i; exact coordPartialDeriv_neg i f x

theorem gradient_const_smul (c : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    gradient (fun y ↦ c • f y) x = c • gradient f x := by
  ext i; exact coordPartialDeriv_const_smul i c f x

theorem gradient_add {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y + g y) x = gradient f x + gradient g x := by
  ext i; exact coordPartialDeriv_add hf hg

theorem gradient_sub {f g : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    gradient (fun y ↦ f y - g y) x = gradient f x - gradient g x := by
  ext i; exact coordPartialDeriv_sub hf hg

/-- `ContDiff` closure of `VectorCalculus.gradient`. -/
theorem ContDiff.gradient {m k : WithTop ℕ∞} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ m f) (hk : k + 1 ≤ m) : ContDiff ℝ k (VectorCalculus.gradient f) :=
  contDiff_pi.mpr fun i ↦ ContDiff.coordPartialDeriv hf hk i

@[simp, grind =]
theorem divergence_zero (x : Fin n → ℝ) :
    divergence (0 : (Fin n → ℝ) → (Fin n → ℝ)) x = 0 := by simp [divergence_def]

@[simp]
theorem divergence_const (c : Fin n → ℝ) (x : Fin n → ℝ) :
    divergence (fun _ : Fin n → ℝ ↦ c) x = 0 := by simp [divergence_def]

theorem divergence_neg (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    divergence (fun y ↦ -F y) x = -divergence F x := by
  simp [divergence_def, coordPartialDeriv_neg]

theorem divergence_const_smul (c : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    divergence (fun y ↦ c • F y) x = c * divergence F x := by
  simp [divergence_def, coordPartialDeriv_const_smul, Finset.mul_sum]

theorem divergence_add {F G : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y + G y) x = divergence F x + divergence G x := by
  simp [divergence_def, coordPartialDeriv_add hF hG, Finset.sum_add_distrib]

theorem divergence_sub {F G : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) :
    divergence (fun y ↦ F y - G y) x = divergence F x - divergence G x := by
  simp [divergence_def, coordPartialDeriv_sub hF hG, Finset.sum_sub_distrib]

/-- `ContDiff` closure of `VectorCalculus.divergence`. -/
theorem ContDiff.divergence {m k : WithTop ℕ∞} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ContDiff ℝ m F) (hk : k + 1 ≤ m) : ContDiff ℝ k (VectorCalculus.divergence F) := by
  have heq : VectorCalculus.divergence F = fun x ↦ ∑ i : Fin n,
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
        (VectorCalculus.coordPartialDeriv i F x) := by ext x; exact divergence_def F x
  rw [heq]
  exact ContDiff.sum fun i _ ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
      (ContDiff.coordPartialDeriv hF hk i)

/-- Jacobian-trace characterization of `VectorCalculus.divergence`. -/
theorem divergence_eq_linearMap_trace (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    divergence F x = LinearMap.trace ℝ (Fin n → ℝ) (fderiv ℝ F x).toLinearMap := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin n)), Matrix.trace, divergence_def]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]; rfl

/-- Explicit coordinate-Jacobian matrix-trace characterization of `VectorCalculus.divergence`. -/
theorem divergence_eq_matrix_trace (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    divergence F x = Matrix.trace (Matrix.of fun i j : Fin n ↦ coordPartialDeriv j F x i) := by
  rw [divergence_def, Matrix.trace]; simp

@[simp, grind =]
theorem laplacian_zero (x : Fin n → ℝ) : laplacian (0 : (Fin n → ℝ) → E) x = 0 := by
  rw [← laplacian_comp_ofLp (0 : (Fin n → ℝ) → E) (WithLp.toLp 2 x)]
  exact EuclideanSpace.laplacian_zero _

@[simp]
theorem laplacian_const (c : E) (x : Fin n → ℝ) : laplacian (fun _ : Fin n → ℝ ↦ c) x = 0 := by
  rw [← laplacian_comp_ofLp (fun _ ↦ c) (WithLp.toLp 2 x)]
  exact EuclideanSpace.laplacian_const c _

theorem laplacian_neg (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) :
    laplacian (fun y ↦ -f y) x = -laplacian f x := by
  rw [← laplacian_comp_ofLp (fun y ↦ -f y) (WithLp.toLp 2 x),
    ← laplacian_comp_ofLp f (WithLp.toLp 2 x)]
  exact EuclideanSpace.laplacian_neg (fun y ↦ f y.ofLp) _

theorem laplacian_const_smul (c : ℝ) (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) :
    laplacian (fun y ↦ c • f y) x = c • laplacian f x := by
  rw [← laplacian_comp_ofLp (fun y ↦ c • f y) (WithLp.toLp 2 x),
    ← laplacian_comp_ofLp f (WithLp.toLp 2 x)]
  exact EuclideanSpace.laplacian_const_smul c (fun y ↦ f y.ofLp) _

theorem laplacian_add {f g : (Fin n → ℝ) → E} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y ↦ f y + g y) x = laplacian f x + laplacian g x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  rw [← laplacian_comp_ofLp (fun y ↦ f y + g y) (WithLp.toLp 2 x),
    ← laplacian_comp_ofLp f (WithLp.toLp 2 x), ← laplacian_comp_ofLp g (WithLp.toLp 2 x)]
  exact EuclideanSpace.laplacian_add (hf.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt)
    (hg.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt)

theorem laplacian_sub {f g : (Fin n → ℝ) → E} {x : Fin n → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    laplacian (fun y ↦ f y - g y) x = laplacian f x - laplacian g x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  rw [← laplacian_comp_ofLp (fun y ↦ f y - g y) (WithLp.toLp 2 x),
    ← laplacian_comp_ofLp f (WithLp.toLp 2 x), ← laplacian_comp_ofLp g (WithLp.toLp 2 x)]
  exact EuclideanSpace.laplacian_sub (hf.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt)
    (hg.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt)

/-- `ContDiff` closure of `VectorCalculus.laplacian`. -/
theorem ContDiff.laplacian {m k : WithTop ℕ∞} {f : (Fin n → ℝ) → E}
    (hf : ContDiff ℝ m f) (hk : k + 2 ≤ m) : ContDiff ℝ k (VectorCalculus.laplacian f) := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have heq : VectorCalculus.laplacian f = (EuclideanSpace.laplacian (fun y ↦ f y.ofLp)) ∘ e.symm :=
    by ext x; simp [e]
  rw [heq]
  exact (EuclideanSpace.ContDiff.laplacian (hf.comp e.contDiff) hk).comp e.symm.contDiff

/-- Hessian-trace characterization of `VectorCalculus.laplacian`. -/
theorem laplacian_eq_matrix_trace_hessian (f : (Fin n → ℝ) → E) (x : Fin n → ℝ) :
    laplacian f x =
      Matrix.trace (Matrix.of fun i j : Fin n ↦
        coordPartialDeriv i (coordPartialDeriv j f) x) := by
  rw [laplacian_def, Matrix.trace]; simp

/-- The classical identity `div (grad f) = Δ f` on `Fin n → ℝ`. -/
theorem divergence_gradient {f : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ (gradient f) x) : divergence (gradient f) x = laplacian f x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hgrad : _root_.gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp) =
      fun y ↦ WithLp.toLp 2 (gradient f y.ofLp) := by
    ext y i; exact congrFun (gradient_comp_ofLp f y) i
  have hdiff : DifferentiableAt ℝ
      (_root_.gradient (fun y : EuclideanSpace ℝ (Fin n) ↦ f y.ofLp)) (WithLp.toLp 2 x) := by
    rw [hgrad]
    have hcomp : DifferentiableAt ℝ (gradient f ∘ e) (WithLp.toLp 2 x) :=
      hf.comp (WithLp.toLp 2 x) e.differentiableAt
    exact e.symm.differentiableAt.comp (WithLp.toLp 2 x) hcomp
  have h := EuclideanSpace.divergence_gradient hdiff
  rw [hgrad] at h
  simpa using h

@[simp, grind =]
theorem vecLaplacian_zero (x : Fin n → ℝ) :
    vecLaplacian (0 : (Fin n → ℝ) → (Fin n → ℝ)) x = 0 := by ext j; exact laplacian_zero x

@[simp]
theorem vecLaplacian_const (c : Fin n → ℝ) (x : Fin n → ℝ) :
    vecLaplacian (fun _ : Fin n → ℝ ↦ c) x = 0 := by ext j; exact laplacian_const (c j) x

theorem vecLaplacian_neg (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    vecLaplacian (fun y ↦ -F y) x = -vecLaplacian F x := by
  ext j; exact laplacian_neg (fun y ↦ F y j) x

theorem vecLaplacian_const_smul (c : ℝ) (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    vecLaplacian (fun y ↦ c • F y) x = c • vecLaplacian F x := by
  ext j; exact laplacian_const_smul c (fun y ↦ F y j) x

theorem vecLaplacian_add {F G : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    vecLaplacian (fun y ↦ F y + G y) x = vecLaplacian F x + vecLaplacian G x := by
  ext j
  exact laplacian_add
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.contDiffAt.comp x hF)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.contDiffAt.comp x hG)

theorem vecLaplacian_sub {F G : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hF : ContDiffAt ℝ 2 F x) (hG : ContDiffAt ℝ 2 G x) :
    vecLaplacian (fun y ↦ F y - G y) x = vecLaplacian F x - vecLaplacian G x := by
  ext j
  exact laplacian_sub
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.contDiffAt.comp x hF)
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.contDiffAt.comp x hG)

/-- `ContDiff` closure of `VectorCalculus.vecLaplacian`. -/
theorem ContDiff.vecLaplacian {m k : WithTop ℕ∞} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ContDiff ℝ m F) (hk : k + 2 ≤ m) : ContDiff ℝ k (VectorCalculus.vecLaplacian F) :=
  contDiff_pi.mpr fun j ↦
    ContDiff.laplacian
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).contDiff.comp hF) hk

/-- For a `C²` vector field on `Fin n → ℝ`, `vecLaplacian F x` agrees with `laplacian F x`. -/
theorem vecLaplacian_eq_laplacian {F : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hF : ContDiffAt ℝ 2 F x) : vecLaplacian F x = laplacian F x := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hF' : ContDiffAt ℝ 2
      (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (F y.ofLp)) (WithLp.toLp 2 x) :=
    e.symm.contDiff.contDiffAt.comp (WithLp.toLp 2 x)
      (hF.comp (WithLp.toLp 2 x) e.contDiff.contDiffAt)
  have h := congrArg WithLp.ofLp (EuclideanSpace.vecLaplacian_eq_laplacian hF')
  rw [vecLaplacian_comp_ofLp] at h
  have hlap : (EuclideanSpace.laplacian
      (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (F y.ofLp)) (WithLp.toLp 2 x)).ofLp =
      laplacian F x := by
    rw [EuclideanSpace.laplacian_def, laplacian_def, WithLp.ofLp_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner : EuclideanSpace.coordPartialDeriv i
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (F y.ofLp)) =
        fun y ↦ WithLp.toLp 2 (coordPartialDeriv i F y.ofLp) :=
      funext fun y ↦ coordPartialDeriv_toLp_comp_ofLp i F y
    rw [hinner, coordPartialDeriv_toLp_comp_ofLp]
  simpa [hlap] using h

end Properties

section Witnesses

private lemma hasDerivAt_coord_sq (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.coordPartialDeriv i
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2) x =
      if i = 0 then 2 * x.ofLp 0 else 4 * x.ofLp 1 := by
  have h0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
  have h1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
  have hsq0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 0 * y.ofLp 0) x :=
    h0.mul h0
  have hsq1 : DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • (y.ofLp 1 * y.ofLp 1)) x :=
    (h1.mul h1).const_smul (2 : ℝ)
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2) =
      fun y ↦ y.ofLp 0 * y.ofLp 0 + (2 : ℝ) • (y.ofLp 1 * y.ofLp 1) := by ext y; ring
  rw [hfun, EuclideanSpace.coordPartialDeriv_add hsq0 hsq1,
    EuclideanSpace.coordPartialDeriv_const_smul, EuclideanSpace.coordPartialDeriv_mul h0 h0,
    EuclideanSpace.coordPartialDeriv_mul h1 h1,
    EuclideanSpace.coordPartialDeriv_coord, EuclideanSpace.coordPartialDeriv_coord]
  fin_cases i <;> simp <;> ring

/-- Non-vacuity witness on `ℝ²`: coordinate partial derivatives of `x₀² + 2 x₁²`. -/
theorem witness_quadratic_coordPartialDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.coordPartialDeriv 0
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2) x =
      2 * x.ofLp 0 ∧
    EuclideanSpace.coordPartialDeriv 1
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2) x =
      4 * x.ofLp 1 :=
  ⟨by simpa using hasDerivAt_coord_sq 0 x, by simpa using hasDerivAt_coord_sq 1 x⟩

/-- Non-vacuity witness on `ℝ²`: gradient of `x₀² + 2 x₁²` equals `(2 x₀, 4 x₁)`. -/
theorem witness_quadratic_gradient (x : EuclideanSpace ℝ (Fin 2)) :
    _root_.gradient
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2) x =
      WithLp.toLp 2 ![2 * x.ofLp 0, 4 * x.ofLp 1] := by
  ext i
  rw [EuclideanSpace.ofLp_gradient_eq_coordPartialDeriv, hasDerivAt_coord_sq]
  fin_cases i <;> simp

/-- Non-vacuity witness on `ℝ²`: coordinate Laplacian, `Δ`, and tuple Laplacian of
`x₀² + 2 x₁²` all equal `6`. -/
theorem witness_quadratic_laplacian (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.laplacian
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2) x = 6 ∧
    Δ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2 : ℝ)) x = 6 ∧
    laplacian (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 + 2 * (y 1) ^ 2) x.ofLp = 6 := by
  have hpd0 : EuclideanSpace.coordPartialDeriv 0
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2) =
      fun y ↦ (2 : ℝ) • y.ofLp 0 := by ext y; simpa [smul_eq_mul] using hasDerivAt_coord_sq 0 y
  have hpd1 : EuclideanSpace.coordPartialDeriv 1
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2) =
      fun y ↦ (4 : ℝ) • y.ofLp 1 := by ext y; simpa [smul_eq_mul] using hasDerivAt_coord_sq 1 y
  have hlap : EuclideanSpace.laplacian
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2) x = 6 := by
    rw [EuclideanSpace.laplacian_def, Fin.sum_univ_two, hpd0, hpd1,
      EuclideanSpace.coordPartialDeriv_const_smul, EuclideanSpace.coordPartialDeriv_const_smul,
      EuclideanSpace.coordPartialDeriv_coord, EuclideanSpace.coordPartialDeriv_coord]
    norm_num
  have hcd : ContDiff ℝ 2
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ ((y.ofLp 0) ^ 2 + 2 * (y.ofLp 1) ^ 2 : ℝ)) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2).add
      (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.pow 2))
  exact ⟨hlap,
    by rw [← EuclideanSpace.laplacian_eq_innerProductSpace_laplacian_of_contDiffAt hcd.contDiffAt]
       exact hlap,
    by rw [← laplacian_comp_ofLp (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 + 2 * (y 1) ^ 2) x]; exact hlap⟩

/-- Non-vacuity witness on `ℝ²`: divergence of `F(x) = (2 x₀, 3 x₁)` equals `5` in both
`EuclideanSpace` and `VectorCalculus`. -/
theorem witness_linear_divergence (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace.divergence
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * y.ofLp 0, 3 * y.ofLp 1]) x = 5 ∧
    divergence (fun y : Fin 2 → ℝ ↦ ![2 * y 0, 3 * y 1]) x.ofLp = 5 := by
  have hdiv : EuclideanSpace.divergence
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * y.ofLp 0, 3 * y.ofLp 1]) x = 5 := by
    have hdiff : DifferentiableAt ℝ
        (fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![2 * y.ofLp 0, 3 * y.ofLp 1]) x := by
      have hpi : DifferentiableAt ℝ
          (fun y : EuclideanSpace ℝ (Fin 2) ↦ ![2 * y.ofLp 0, 3 * y.ofLp 1]) x := by
        rw [differentiableAt_pi]; intro j
        fin_cases j
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt).const_mul (2 : ℝ)
        · exact ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt).const_mul (3 : ℝ)
      exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.differentiableAt.comp x hpi
    rw [EuclideanSpace.divergence_eq_sum_coordPartialDeriv_comp hdiff, Fin.sum_univ_two]
    have h0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ![2 * y.ofLp 0, 3 * y.ofLp 1]).ofLp 0) =
        fun y ↦ (2 : ℝ) • y.ofLp 0 := by ext y; simp [smul_eq_mul]
    have h1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (WithLp.toLp 2 ![2 * y.ofLp 0, 3 * y.ofLp 1]).ofLp 1) =
        fun y ↦ (3 : ℝ) • y.ofLp 1 := by ext y; simp [smul_eq_mul]
    rw [h0, h1, EuclideanSpace.coordPartialDeriv_const_smul,
      EuclideanSpace.coordPartialDeriv_const_smul, EuclideanSpace.coordPartialDeriv_coord,
      EuclideanSpace.coordPartialDeriv_coord]
    norm_num
  exact ⟨hdiv, by
    rw [← divergence_comp_ofLp (fun y : Fin 2 → ℝ ↦ ![2 * y 0, 3 * y 1]) x]
    exact hdiv⟩

end Witnesses

end VectorCalculus
