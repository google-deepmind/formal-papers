module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Curvilinear Coordinate Jacobians, Jacobi's Formula, and the Piola Identity

This module develops general-dimension coordinate calculus on `EuclideanSpace ℝ (Fin D)`
(`TauCeti.CoordinateSpace D`), bridging `TauCeti.coordinateDeriv`,
`Matrix.fderiv_det_apply_adjugate`, and `Matrix.sum_fderiv_adjugate_eq_zero_of_comm` into a
self-contained API for curvilinear coordinate transformations.

## Main declarations

* `PaperLib.Curvilinear.partialDeriv`: first-order partial derivative `∂_i f(x)` along the `i`-th
  standard basis vector of `EuclideanSpace ℝ (Fin D)`, defined via
  `TauCeti.coordinateDeriv [i] f x`.
* `PaperLib.Curvilinear.partialDeriv_comp`, `PaperLib.Curvilinear.partialDeriv_comm`: multivariate
  chain rule and Schwarz symmetry of mixed second partial derivatives for `C²` functions.
* `PaperLib.Curvilinear.jacobianMatrix`, `PaperLib.Curvilinear.jacobianDet`: the Jacobian matrix
  `(∂Φ^i / ∂ξ^j)_{i, j}` and Jacobian determinant `det (DΦ)` of a map
  `Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)`.
* `PaperLib.Curvilinear.jacobianMatrix_comp_inv_left`,
  `PaperLib.Curvilinear.jacobianMatrix_comp_inv_right`,
  `PaperLib.Curvilinear.jacobianMatrix_inv_eq`, `PaperLib.Curvilinear.jacobianDet_inv_eq`: inverse
  Jacobian identities and Kronecker delta contractions
  (`PaperLib.Curvilinear.sum_partialDeriv_inv_mul_fwd`,
  `PaperLib.Curvilinear.sum_partialDeriv_fwd_mul_inv`) for local diffeomorphisms.
* `PaperLib.Curvilinear.partialDeriv_jacobianDet_adjugate`,
  `PaperLib.Curvilinear.partialDeriv_jacobianDet`: Jacobi's formula for partial derivatives of the
  Jacobian determinant, both unconditionally in adjugate form and in inverse-Jacobian form for
  local diffeomorphisms.
* `PaperLib.Curvilinear.partialDeriv_inv_jacobian_entry`,
  `PaperLib.Curvilinear.partialDeriv_second_inv`: first and second derivative formulas for the
  inverse coordinate map.
* `PaperLib.Curvilinear.piola_identity_adjugate`, `PaperLib.Curvilinear.piola_identity`,
  `PaperLib.Curvilinear.piola_identity_expanded`: the metric (Piola) identity
  `∑_i ∂_i (J ∂_α Ψ^i ∘ Φ) = 0`, proved unconditionally in adjugate form and in inverse-Jacobian
  form for local `C²` diffeomorphisms.
* `PaperLib.Curvilinear.shearScaleMap`, `PaperLib.Curvilinear.nonlinearShearMap`: concrete `C²`
  diffeomorphism witnesses on `EuclideanSpace ℝ (Fin 2)` exhibiting nontrivial Jacobian
  determinants, nonzero second inverse derivatives, and the Piola identity.

## References

* Farzam Dadgar-Rad, Mokarram Hossain, *A micropolar shell model for hard-magnetic soft
  materials*, arXiv:2207.10480 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Matrix.Norms.Operator

namespace PaperLib.Curvilinear

/-! ### First-order partial derivatives -/

section PartialDeriv

variable {D : ℕ}

/-- First-order partial derivative `∂_i f(x)` of a scalar function on `EuclideanSpace ℝ (Fin D)`,
defined via `TauCeti.coordinateDeriv [i] f x`. -/
noncomputable def partialDeriv (i : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  TauCeti.coordinateDeriv [i] f x

theorem partialDeriv_def (i : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i f x = TauCeti.coordinateDeriv [i] f x := (rfl)

@[simp]
theorem partialDeriv_eq_fderiv (i : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i f x = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [partialDeriv_def, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

/-- Helper: the `j`-th coordinate projection on `EuclideanSpace ℝ (Fin D)` as a `ℝ`-CLM. -/
private noncomputable abbrev coordProj (j : Fin D) : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ :=
  EuclideanSpace.proj j

private theorem coordProj_contDiffAt {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : ContDiffAt ℝ 2 Φ x) (i : Fin D) :
    ContDiffAt ℝ 2 (fun y ↦ Φ y i) x :=
  (coordProj i).contDiff.contDiffAt.comp x hΦ

/-- The partial derivative of a constant function vanishes. -/
theorem partialDeriv_const (i : Fin D) (c : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (fun _ ↦ c) x = 0 := by
  simp [partialDeriv_eq_fderiv]

/-- Partial differentiation is additive on functions differentiable at `x`. -/
theorem partialDeriv_add {f g : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin D) :
    partialDeriv i (fun y ↦ f y + g y) x = partialDeriv i f x + partialDeriv i g x := by
  simp only [partialDeriv_eq_fderiv]
  change fderiv ℝ (f + g) x _ = _
  rw [fderiv_add hf hg, add_apply]

/-- Partial differentiation preserves differences of functions differentiable at `x`. -/
theorem partialDeriv_sub {f g : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin D) :
    partialDeriv i (fun y ↦ f y - g y) x = partialDeriv i f x - partialDeriv i g x := by
  simp only [partialDeriv_eq_fderiv]
  change fderiv ℝ (f - g) x _ = _
  rw [fderiv_sub hf hg, sub_apply]

/-- Partial differentiation commutes with negation. -/
theorem partialDeriv_neg (i : Fin D) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (fun y ↦ -f y) x = -partialDeriv i f x := by
  simp only [partialDeriv_eq_fderiv]
  change fderiv ℝ (-f) x _ = _
  rw [fderiv_neg, neg_apply]

/-- Partial differentiation commutes with scalar multiplication. -/
theorem partialDeriv_smul (i : Fin D) (c : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (fun y ↦ c • f y) x = c • partialDeriv i f x := by
  simp only [partialDeriv_def]
  exact congrFun (TauCeti.coordinateDeriv_const_smul [i] f c) x

/-- Partial differentiation commutes with multiplication by a scalar constant. -/
theorem partialDeriv_const_mul (i : Fin D) (c : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (fun y ↦ c * f y) x = c * partialDeriv i f x :=
  partialDeriv_smul i c f x

/-- Product rule for first-order partial derivatives. -/
theorem partialDeriv_mul {f g : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin D) :
    partialDeriv i (fun y ↦ f y * g y) x =
      partialDeriv i f x * g x + f x * partialDeriv i g x := by
  simp only [partialDeriv_eq_fderiv]
  rw [fderiv_fun_mul hf hg]
  simp [mul_comm, add_comm]

/-- Reciprocal rule for first-order partial derivatives at a nonvanishing point. -/
theorem partialDeriv_inv {f : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f x) (hfx : f x ≠ 0) (i : Fin D) :
    partialDeriv i (fun y ↦ (f y)⁻¹) x = -partialDeriv i f x / (f x) ^ 2 := by
  have hcomp := (hasDerivAt_inv hfx).hasFDerivAt.comp x hf.hasFDerivAt
  rw [partialDeriv_eq_fderiv, partialDeriv_eq_fderiv]
  change fderiv ℝ ((fun y ↦ y⁻¹) ∘ f) x (EuclideanSpace.single i 1) = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul]
  ring

/-- Quotient rule for first-order partial derivatives at a point where the denominator is nonzero.
-/
theorem partialDeriv_div {f g : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hgx : g x ≠ 0) (i : Fin D) :
    partialDeriv i (fun y ↦ f y / g y) x =
      (partialDeriv i f x * g x - f x * partialDeriv i g x) / (g x) ^ 2 := by
  have heq : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ := by
    funext y
    exact div_eq_mul_inv (f y) (g y)
  rw [heq, partialDeriv_mul hf (hg.fun_inv hgx) i, partialDeriv_inv hg hgx i]
  field_simp [hgx]
  ring

/-- Partial differentiation commutes with finite sums of functions differentiable at `x`. -/
theorem partialDeriv_finset_sum {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) (i : Fin D) :
    partialDeriv i (fun y ↦ ∑ a ∈ s, f a y) x = ∑ a ∈ s, partialDeriv i (f a) x := by
  simp only [partialDeriv_eq_fderiv]
  rw [fderiv_fun_sum hf, sum_apply]

/-- The partial derivative of the `j`-th coordinate function in direction `i` is the Kronecker
delta `δ_{ji}`. -/
theorem partialDeriv_coord (i j : Fin D) (x : EuclideanSpace ℝ (Fin D)) :
    partialDeriv i (fun y ↦ y j) x = if j = i then 1 else 0 := by
  have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin D) ↦ y j) (coordProj j) x :=
    (coordProj j).hasFDerivAt
  simp [partialDeriv_eq_fderiv, hproj.fderiv, coordProj]

/-- Local congruence: partial derivatives at `x` depend only on the germ of the function at `x`. -/
theorem partialDeriv_congr_eventuallyEq {f g : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (h : f =ᶠ[nhds x] g) (i : Fin D) :
    partialDeriv i f x = partialDeriv i g x := by
  simp only [partialDeriv_eq_fderiv, h.fderiv_eq]

/-- Helper: the `α`-th coordinate of `fderiv ℝ Φ x v` is the derivative of `y ↦ Φ y α` along `v`.
-/
private theorem fderiv_coord_apply {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΦ : DifferentiableAt ℝ Φ x) (α : Fin D)
    (v : EuclideanSpace ℝ (Fin D)) :
    fderiv ℝ (fun y ↦ Φ y α) x v = fderiv ℝ Φ x v α := by
  have h := ((coordProj α).hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  simpa [Function.comp_def, coordProj] using
    congrArg (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ ↦ L v) h

/-- **Multivariate chain rule** for first-order partial derivatives on `EuclideanSpace ℝ (Fin D)`.
-/
theorem partialDeriv_comp {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {x : EuclideanSpace ℝ (Fin D)}
    (hf : DifferentiableAt ℝ f (Φ x)) (hΦ : DifferentiableAt ℝ Φ x) (i : Fin D) :
    partialDeriv i (fun y ↦ f (Φ y)) x =
      ∑ α : Fin D, partialDeriv α f (Φ x) * partialDeriv i (fun y ↦ Φ y α) x := by
  have hcomp := (hf.hasFDerivAt.comp x hΦ.hasFDerivAt).fderiv
  simp only [partialDeriv_eq_fderiv]
  change fderiv ℝ (f ∘ Φ) x (EuclideanSpace.single i 1) = _
  rw [hcomp, ContinuousLinearMap.comp_apply,
    (fderiv ℝ f (Φ x)).apply_eq_sum_single (fderiv ℝ Φ x (EuclideanSpace.single i 1))]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [smul_eq_mul, mul_comm, fderiv_coord_apply hΦ α (EuclideanSpace.single i 1)]

/-- The first-order partial derivative of a `C²` function at `x` is differentiable at `x`. -/
theorem differentiableAt_partialDeriv {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {x : EuclideanSpace ℝ (Fin D)} (hf : ContDiffAt ℝ 2 f x) (i : Fin D) :
    DifferentiableAt ℝ (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfun : partialDeriv i f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) := by
    funext y
    exact partialDeriv_eq_fderiv i f y
  rw [hfun]
  exact hfd.clm_apply (differentiableAt_const _)

/-- **Schwarz's theorem** (symmetry of mixed second partial derivatives) for functions `C²` at `x`.
-/
theorem partialDeriv_comm {f : EuclideanSpace ℝ (Fin D) → ℝ} {x : EuclideanSpace ℝ (Fin D)}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin D) :
    partialDeriv i (partialDeriv j f) x = partialDeriv j (partialDeriv i f) x := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hsymm := hf.isSymmSndFDerivAt (by norm_num)
  have hstep : ∀ a b : Fin D, partialDeriv a (partialDeriv b f) x =
      fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    intro a b
    have hfun : partialDeriv b f = fun y ↦ fderiv ℝ f y (EuclideanSpace.single b 1) := by
      funext y
      exact partialDeriv_eq_fderiv b f y
    rw [partialDeriv_eq_fderiv, hfun,
      fderiv_clm_apply hfd (differentiableAt_const (EuclideanSpace.single b 1))]
    simp
  rw [hstep i j, hstep j i]
  exact hsymm.eq (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

end PartialDeriv

/-! ### Jacobian matrix and determinant -/

section Jacobian

variable {D : ℕ}

/-- The Jacobian matrix `J_Φ(x)` of a map `Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)`,
with `(i, j)`-entry `∂Φ^i / ∂ξ^j (x)`. -/
noncomputable def jacobianMatrix (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ partialDeriv j (fun y ↦ Φ y i) x

theorem jacobianMatrix_def (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    jacobianMatrix Φ x = Matrix.of fun i j ↦ partialDeriv j (fun y ↦ Φ y i) x := (rfl)

@[simp]
theorem jacobianMatrix_apply (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    jacobianMatrix Φ x i j = partialDeriv j (fun y ↦ Φ y i) x := (rfl)

/-- The Jacobian determinant `det (J_Φ(x))` of a map
`Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)`. -/
noncomputable def jacobianDet (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (jacobianMatrix Φ x).det

theorem jacobianDet_eq_det (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    jacobianDet Φ x = (jacobianMatrix Φ x).det := (rfl)

@[simp]
theorem jacobianMatrix_id (x : EuclideanSpace ℝ (Fin D)) :
    jacobianMatrix id x = 1 := by
  ext i j
  simp only [jacobianMatrix_apply, id_eq, Matrix.one_apply]
  exact partialDeriv_coord j i x

@[simp]
theorem jacobianDet_id (x : EuclideanSpace ℝ (Fin D)) :
    jacobianDet id x = 1 := by
  rw [jacobianDet_eq_det, jacobianMatrix_id, Matrix.det_one]

/-- Local congruence for the Jacobian matrix. -/
theorem jacobianMatrix_congr_eventuallyEq
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {x : EuclideanSpace ℝ (Fin D)}
    (h : Φ =ᶠ[nhds x] Ψ) :
    jacobianMatrix Φ x = jacobianMatrix Ψ x := by
  ext i j
  simp only [jacobianMatrix_apply]
  refine partialDeriv_congr_eventuallyEq ?_ j
  filter_upwards [h] with y hy
  exact congrArg (fun z : EuclideanSpace ℝ (Fin D) ↦ z i) hy

/-- Local congruence for the Jacobian determinant. -/
theorem jacobianDet_congr_eventuallyEq
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {x : EuclideanSpace ℝ (Fin D)}
    (h : Φ =ᶠ[nhds x] Ψ) :
    jacobianDet Φ x = jacobianDet Ψ x := by
  rw [jacobianDet_eq_det, jacobianDet_eq_det, jacobianMatrix_congr_eventuallyEq h]

/-- Chain rule for the Jacobian matrix of a composition. -/
theorem jacobianMatrix_comp {Ψ Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΨ : DifferentiableAt ℝ Ψ (Φ x))
    (hΦ : DifferentiableAt ℝ Φ x) :
    jacobianMatrix (Ψ ∘ Φ) x = jacobianMatrix Ψ (Φ x) * jacobianMatrix Φ x := by
  ext i j
  simp only [jacobianMatrix_apply, Function.comp_apply, Matrix.mul_apply]
  exact partialDeriv_comp ((coordProj i).differentiableAt.comp (Φ x) hΨ) hΦ j

/-- Multiplicativity of the Jacobian determinant under composition. -/
theorem jacobianDet_comp {Ψ Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {x : EuclideanSpace ℝ (Fin D)} (hΨ : DifferentiableAt ℝ Ψ (Φ x))
    (hΦ : DifferentiableAt ℝ Φ x) :
    jacobianDet (Ψ ∘ Φ) x = jacobianDet Ψ (Φ x) * jacobianDet Φ x := by
  rw [jacobianDet_eq_det, jacobianMatrix_comp hΨ hΦ, Matrix.det_mul, jacobianDet_eq_det,
    jacobianDet_eq_det]

/-- Left inverse Jacobian identity: if `Ψ (Φ y) = y` near `ξ` with both maps differentiable, then
`J_Ψ(Φ ξ) * J_Φ(ξ) = 1`. -/
theorem jacobianMatrix_comp_inv_left {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ξ : EuclideanSpace ℝ (Fin D)} (hΨ : DifferentiableAt ℝ Ψ (Φ ξ))
    (hΦ : DifferentiableAt ℝ Φ ξ) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    jacobianMatrix Ψ (Φ ξ) * jacobianMatrix Φ ξ = 1 := by
  have hEq : (Ψ ∘ Φ) =ᶠ[nhds ξ] id := hΨΦ
  rw [← jacobianMatrix_comp hΨ hΦ, jacobianMatrix_congr_eventuallyEq hEq, jacobianMatrix_id]

/-- The Jacobian matrix of a local left inverse `Ψ` at `Φ ξ` equals `(J_Φ(ξ))⁻¹`. -/
theorem jacobianMatrix_inv_eq {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ξ : EuclideanSpace ℝ (Fin D)} (hΨ : DifferentiableAt ℝ Ψ (Φ ξ))
    (hΦ : DifferentiableAt ℝ Φ ξ) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    jacobianMatrix Ψ (Φ ξ) = (jacobianMatrix Φ ξ)⁻¹ :=
  (Matrix.inv_eq_left_inv (jacobianMatrix_comp_inv_left hΨ hΦ hΨΦ)).symm

/-- A map with a differentiable local left inverse at `ξ` has nonzero Jacobian determinant at `ξ`.
-/
theorem jacobianDet_ne_zero_of_local_inv
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΨ : DifferentiableAt ℝ Ψ (Φ ξ)) (hΦ : DifferentiableAt ℝ Φ ξ)
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    jacobianDet Φ ξ ≠ 0 := by
  have hEq : (Ψ ∘ Φ) =ᶠ[nhds ξ] id := hΨΦ
  have hmul : jacobianDet Ψ (Φ ξ) * jacobianDet Φ ξ = 1 := by
    rw [← jacobianDet_comp hΨ hΦ, jacobianDet_congr_eventuallyEq hEq, jacobianDet_id]
  exact right_ne_zero_of_mul_eq_one hmul

/-- Right inverse Jacobian identity: if `Ψ (Φ y) = y` near `ξ` with both maps differentiable, then
`J_Φ(ξ) * J_Ψ(Φ ξ) = 1`. -/
theorem jacobianMatrix_comp_inv_right {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ξ : EuclideanSpace ℝ (Fin D)} (hΨ : DifferentiableAt ℝ Ψ (Φ ξ))
    (hΦ : DifferentiableAt ℝ Φ ξ) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    jacobianMatrix Φ ξ * jacobianMatrix Ψ (Φ ξ) = 1 := by
  rw [jacobianMatrix_inv_eq hΨ hΦ hΨΦ]
  exact Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (jacobianDet_ne_zero_of_local_inv hΨ hΦ hΨΦ))

/-- The Jacobian determinant of a local left inverse `Ψ` at `Φ ξ` is `(jacobianDet Φ ξ)⁻¹`. -/
theorem jacobianDet_inv_eq {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ξ : EuclideanSpace ℝ (Fin D)} (hΨ : DifferentiableAt ℝ Ψ (Φ ξ))
    (hΦ : DifferentiableAt ℝ Φ ξ) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    jacobianDet Ψ (Φ ξ) = (jacobianDet Φ ξ)⁻¹ := by
  have hEq : (Ψ ∘ Φ) =ᶠ[nhds ξ] id := hΨΦ
  have hmul : jacobianDet Ψ (Φ ξ) * jacobianDet Φ ξ = 1 := by
    rw [← jacobianDet_comp hΨ hΦ, jacobianDet_congr_eventuallyEq hEq, jacobianDet_id]
  exact eq_inv_of_mul_eq_one_left hmul

/-- Entrywise Kronecker delta identity `∑_α ∂_α Ψ^i(Φ ξ) ∂_j Φ^α(ξ) = δ_{ij}`. -/
theorem sum_partialDeriv_inv_mul_fwd {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ξ : EuclideanSpace ℝ (Fin D)} (hΨ : DifferentiableAt ℝ Ψ (Φ ξ))
    (hΦ : DifferentiableAt ℝ Φ ξ) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (i j : Fin D) :
    ∑ α : Fin D, partialDeriv α (fun x ↦ Ψ x i) (Φ ξ) * partialDeriv j (fun y ↦ Φ y α) ξ =
      if i = j then 1 else 0 := by
  have h := congrFun (congrFun (jacobianMatrix_comp_inv_left hΨ hΦ hΨΦ) i) j
  simpa [Matrix.mul_apply, Matrix.one_apply, jacobianMatrix_apply] using h

/-- Entrywise Kronecker delta identity `∑_i ∂_i Φ^α(ξ) ∂_β Ψ^i(Φ ξ) = δ_{αβ}`. -/
theorem sum_partialDeriv_fwd_mul_inv {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ξ : EuclideanSpace ℝ (Fin D)} (hΨ : DifferentiableAt ℝ Ψ (Φ ξ))
    (hΦ : DifferentiableAt ℝ Φ ξ) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (α β : Fin D) :
    ∑ i : Fin D, partialDeriv i (fun y ↦ Φ y α) ξ * partialDeriv β (fun x ↦ Ψ x i) (Φ ξ) =
      if α = β then 1 else 0 := by
  have h := congrFun (congrFun (jacobianMatrix_comp_inv_right hΨ hΦ hΨΦ) α) β
  simpa [Matrix.mul_apply, Matrix.one_apply, jacobianMatrix_apply] using h

/-- The adjugate of the Jacobian matrix of a local diffeomorphism equals `J_Φ · J_Ψ ∘ Φ`. -/
theorem adjugate_jacobianMatrix_eq {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {ξ : EuclideanSpace ℝ (Fin D)} (hΨ : DifferentiableAt ℝ Ψ (Φ ξ))
    (hΦ : DifferentiableAt ℝ Φ ξ) (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) :
    (jacobianMatrix Φ ξ).adjugate = jacobianDet Φ ξ • jacobianMatrix Ψ (Φ ξ) :=
  Matrix.adjugate_eq_det_smul_of_mul_eq_one (jacobianMatrix_comp_inv_right hΨ hΦ hΨΦ)

/-- Each entry of the Jacobian matrix of a `C²` map at `ξ` is differentiable at `ξ`. -/
theorem differentiableAt_jacobianMatrix_entry
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (i j : Fin D) :
    DifferentiableAt ℝ (fun y ↦ jacobianMatrix Φ y i j) ξ :=
  differentiableAt_partialDeriv (coordProj_contDiffAt hΦ i) j

/-- The Jacobian determinant of a `C²` map at `ξ` is differentiable at `ξ`. -/
theorem differentiableAt_jacobianDet
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) :
    DifferentiableAt ℝ (jacobianDet Φ) ξ := by
  let rowsToMatrix : (Fin D → Fin D → ℝ) →L[ℝ] Matrix (Fin D) (Fin D) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin D → Fin D → ℝ ↦ M)).matrixOf }
  have rowsToMatrix_apply (M : Fin D → Fin D → ℝ) : rowsToMatrix M = Matrix.of M := by
    simpa only [LinearEquiv.coe_toLinearMap, Matrix.coe_ofLinearEquiv] using
      congrFun (ContinuousLinearMap.coe_mk' (Matrix.ofLinearEquiv ℝ).toLinearMap _) M
  have hpi : DifferentiableAt ℝ (fun y α i ↦ jacobianMatrix Φ y α i) ξ :=
    differentiableAt_pi.mpr fun α ↦ differentiableAt_pi.mpr fun i ↦
      differentiableAt_jacobianMatrix_entry hΦ α i
  have hmat : DifferentiableAt ℝ (jacobianMatrix Φ) ξ := by
    have hcomp := rowsToMatrix.differentiableAt.comp ξ hpi
    have hfun : (rowsToMatrix ∘ fun y α i ↦ jacobianMatrix Φ y α i) = jacobianMatrix Φ := by
      funext y
      exact (rowsToMatrix_apply (fun α i ↦ jacobianMatrix Φ y α i)).trans (by ext α i; rfl)
    rwa [hfun] at hcomp
  exact (Matrix.differentiable_det (jacobianMatrix Φ ξ)).comp ξ hmat

end Jacobian

/-! ### Jacobi's formula for the Jacobian determinant -/

section JacobiFormula

variable {D : ℕ}

/-- **Jacobi's formula (adjugate form)**: for any map `Φ` that is `C²` at `ξ`, the `j`-th partial
derivative of `jacobianDet Φ` equals the trace of `(jacobianMatrix Φ ξ).adjugate` times the matrix
of second partial derivatives `(∂_j ∂_i Φ^α(ξ))_{α, i}`. No invertibility is required. -/
theorem partialDeriv_jacobianDet_adjugate
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (j : Fin D) :
    partialDeriv j (jacobianDet Φ) ξ =
      ((jacobianMatrix Φ ξ).adjugate *
        Matrix.of fun α i ↦ partialDeriv j (partialDeriv i (fun y ↦ Φ y α)) ξ).trace := by
  let Dmat : EuclideanSpace ℝ (Fin D) →L[ℝ] Fin D → Fin D → ℝ :=
    ContinuousLinearMap.pi fun α ↦ ContinuousLinearMap.pi fun i ↦
      fderiv ℝ (fun y ↦ jacobianMatrix Φ y α i) ξ
  have hDmat : HasFDerivAt (fun y α i ↦ jacobianMatrix Φ y α i) Dmat ξ :=
    hasFDerivAt_pi.mpr fun α ↦ hasFDerivAt_pi.mpr fun i ↦
      (differentiableAt_jacobianMatrix_entry hΦ α i).hasFDerivAt
  let rowsToMatrix : (Fin D → Fin D → ℝ) →L[ℝ] Matrix (Fin D) (Fin D) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin D → Fin D → ℝ ↦ M)).matrixOf }
  have rowsToMatrix_apply (M : Fin D → Fin D → ℝ) : rowsToMatrix M = Matrix.of M := by
    simpa only [LinearEquiv.coe_toLinearMap, Matrix.coe_ofLinearEquiv] using
      congrFun (ContinuousLinearMap.coe_mk' (Matrix.ofLinearEquiv ℝ).toLinearMap _) M
  have hMatrix := rowsToMatrix.hasFDerivAt.comp ξ hDmat
  have hdetComp :=
    (Matrix.differentiable_det (rowsToMatrix (fun α i ↦ jacobianMatrix Φ ξ α i))).hasFDerivAt.comp
      ξ hMatrix
  have hfun : (Matrix.det ∘ rowsToMatrix ∘ fun y α i ↦ jacobianMatrix Φ y α i) =
      jacobianDet Φ := by
    funext y
    simp only [Function.comp_apply, rowsToMatrix_apply, jacobianDet_eq_det]
    rfl
  have h := congrArg (fun L : EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ ↦ L (EuclideanSpace.single j 1))
    hdetComp.fderiv
  have houter := ContinuousLinearMap.comp_apply
    (fderiv ℝ Matrix.det (rowsToMatrix (fun α i ↦ jacobianMatrix Φ ξ α i)))
    (rowsToMatrix.comp Dmat) (EuclideanSpace.single j 1)
  have hinner := ContinuousLinearMap.comp_apply rowsToMatrix Dmat (EuclideanSpace.single j 1)
  have heval := h.trans (houter.trans
    (congrArg (fderiv ℝ Matrix.det (rowsToMatrix (fun α i ↦ jacobianMatrix Φ ξ α i))) hinner))
  have hfd : partialDeriv j (jacobianDet Φ) ξ =
      fderiv ℝ Matrix.det (jacobianMatrix Φ ξ)
        (Matrix.of fun α i ↦ partialDeriv j (partialDeriv i (fun y ↦ Φ y α)) ξ) := by
    rw [partialDeriv_eq_fderiv, ← hfun]
    refine heval.trans ?_
    rw [rowsToMatrix_apply, rowsToMatrix_apply]
    congr 1
    ext α i
    simp only [Matrix.of_apply, Dmat, ContinuousLinearMap.pi_apply, jacobianMatrix_apply]
    exact (partialDeriv_eq_fderiv j (partialDeriv i fun y ↦ Φ y α) ξ).symm
  rw [hfd, Matrix.fderiv_det_apply_adjugate]

/-- **Jacobi's formula (inverse-Jacobian form)**: for a `C²` map `Φ` at `ξ` with a differentiable
local left inverse `Ψ` at `Φ ξ`,
`∂_j J(ξ) = J(ξ) ∑_i ∑_α ∂_α Ψ^i(Φ ξ) ∂_j ∂_i Φ^α(ξ)`. -/
theorem partialDeriv_jacobianDet
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : DifferentiableAt ℝ Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (j : Fin D) :
    partialDeriv j (jacobianDet Φ) ξ =
      jacobianDet Φ ξ * ∑ i : Fin D, ∑ α : Fin D,
        partialDeriv α (fun x ↦ Ψ x i) (Φ ξ) *
          partialDeriv j (partialDeriv i (fun y ↦ Φ y α)) ξ := by
  have hΦ_diff : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by norm_num)
  rw [partialDeriv_jacobianDet_adjugate hΦ j, adjugate_jacobianMatrix_eq hΨ hΦ_diff hΨΦ,
    smul_mul_assoc, Matrix.trace_smul, smul_eq_mul]
  rfl

end JacobiFormula

/-! ### Second derivatives of the inverse coordinate map -/

section InverseSecondDeriv

variable {D : ℕ}

/-- First partial derivative of a pulled-back inverse Jacobian entry `y ↦ ∂_α Ψ^i(Φ y)` at `ξ`. -/
theorem partialDeriv_inv_jacobian_entry
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 2 Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (i α k : Fin D) :
    partialDeriv k (fun y ↦ partialDeriv α (fun z ↦ Ψ z i) (Φ y)) ξ =
      -∑ j : Fin D, ∑ β : Fin D,
        partialDeriv β (fun z ↦ Ψ z i) (Φ ξ) *
          partialDeriv k (partialDeriv j (fun y ↦ Φ y β)) ξ *
          partialDeriv α (fun z ↦ Ψ z j) (Φ ξ) := by
  have hΦ_diff : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by norm_num)
  have hΨ_diff : DifferentiableAt ℝ Ψ (Φ ξ) := hΨ.differentiableAt (by norm_num)
  have hΦ_ev : ∀ᶠ y in nhds ξ, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hΨ_ev : ∀ᶠ y in nhds ξ, DifferentiableAt ℝ Ψ (Φ y) :=
    hΦ_diff.continuousAt.eventually
      ((hΨ.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  have hΨ_comp_diff : ∀ β : Fin D,
      DifferentiableAt ℝ (fun y ↦ partialDeriv β (fun z ↦ Ψ z i) (Φ y)) ξ := fun β ↦
    (differentiableAt_partialDeriv (coordProj_contDiffAt hΨ i) β).comp ξ hΦ_diff
  have hΦ_ent_diff : ∀ β j : Fin D,
      DifferentiableAt ℝ (partialDeriv j (fun y ↦ Φ y β)) ξ := fun β j ↦
    differentiableAt_jacobianMatrix_entry hΦ β j
  -- Differentiate the Kronecker identity `∑_β ∂_β Ψ^i(Φ y) ∂_j Φ^β(y) = δ_{ij}` in direction `k`.
  have hrow : ∀ j : Fin D,
      ∑ β : Fin D,
        (partialDeriv k (fun y ↦ partialDeriv β (fun z ↦ Ψ z i) (Φ y)) ξ *
            partialDeriv j (fun y ↦ Φ y β) ξ +
          partialDeriv β (fun z ↦ Ψ z i) (Φ ξ) *
            partialDeriv k (partialDeriv j (fun y ↦ Φ y β)) ξ) = 0 := by
    intro j
    have hconst : (fun y ↦ ∑ β : Fin D,
        partialDeriv β (fun z ↦ Ψ z i) (Φ y) * partialDeriv j (fun w ↦ Φ w β) y) =ᶠ[nhds ξ]
        fun _ ↦ if i = j then (1 : ℝ) else 0 := by
      filter_upwards [hΨ_ev, hΦ_ev, hΨΦ.eventually_nhds] with y hyΨ hyΦ hyΨΦ
      exact sum_partialDeriv_inv_mul_fwd hyΨ hyΦ hyΨΦ i j
    have hzero : partialDeriv k (fun y ↦ ∑ β : Fin D,
        partialDeriv β (fun z ↦ Ψ z i) (Φ y) * partialDeriv j (fun w ↦ Φ w β) y) ξ = 0 := by
      rw [partialDeriv_congr_eventuallyEq hconst k, partialDeriv_const]
    rw [partialDeriv_finset_sum Finset.univ
      (fun β _ ↦ (hΨ_comp_diff β).fun_mul (hΦ_ent_diff β j)) k] at hzero
    refine (Finset.sum_congr rfl fun β _ ↦ ?_).symm.trans hzero
    exact partialDeriv_mul (hΨ_comp_diff β) (hΦ_ent_diff β j) k
  -- Contract with `∂_α Ψ^j(Φ ξ)` over `j`.
  have hcontract :
      ∑ j : Fin D,
        (∑ β : Fin D,
          (partialDeriv k (fun y ↦ partialDeriv β (fun z ↦ Ψ z i) (Φ y)) ξ *
              partialDeriv j (fun y ↦ Φ y β) ξ +
            partialDeriv β (fun z ↦ Ψ z i) (Φ ξ) *
              partialDeriv k (partialDeriv j (fun y ↦ Φ y β)) ξ)) *
          partialDeriv α (fun z ↦ Ψ z j) (Φ ξ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [hrow j, zero_mul]
  have hsplit :
      partialDeriv k (fun y ↦ partialDeriv α (fun z ↦ Ψ z i) (Φ y)) ξ +
        ∑ j : Fin D, ∑ β : Fin D,
          partialDeriv β (fun z ↦ Ψ z i) (Φ ξ) *
            partialDeriv k (partialDeriv j (fun y ↦ Φ y β)) ξ *
            partialDeriv α (fun z ↦ Ψ z j) (Φ ξ) = 0 := by
    have hlhs :
        ∑ j : Fin D, ∑ β : Fin D,
          partialDeriv k (fun y ↦ partialDeriv β (fun z ↦ Ψ z i) (Φ y)) ξ *
            partialDeriv j (fun y ↦ Φ y β) ξ *
            partialDeriv α (fun z ↦ Ψ z j) (Φ ξ) =
          partialDeriv k (fun y ↦ partialDeriv α (fun z ↦ Ψ z i) (Φ y)) ξ := by
      rw [Finset.sum_comm]
      calc ∑ β : Fin D, ∑ j : Fin D,
              partialDeriv k (fun y ↦ partialDeriv β (fun z ↦ Ψ z i) (Φ y)) ξ *
                partialDeriv j (fun y ↦ Φ y β) ξ *
                partialDeriv α (fun z ↦ Ψ z j) (Φ ξ)
          = ∑ β : Fin D, partialDeriv k (fun y ↦ partialDeriv β (fun z ↦ Ψ z i) (Φ y)) ξ *
              ∑ j : Fin D, partialDeriv j (fun y ↦ Φ y β) ξ *
                partialDeriv α (fun z ↦ Ψ z j) (Φ ξ) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ β : Fin D, partialDeriv k (fun y ↦ partialDeriv β (fun z ↦ Ψ z i) (Φ y)) ξ *
              (if β = α then 1 else 0) := by
            refine Finset.sum_congr rfl fun β _ ↦ ?_
            rw [sum_partialDeriv_fwd_mul_inv hΨ_diff hΦ_diff hΨΦ β α]
        _ = partialDeriv k (fun y ↦ partialDeriv α (fun z ↦ Ψ z i) (Φ y)) ξ := by
            simp
    rw [← hlhs, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hcontract
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ ↦ by ring
  linarith

/-- Explicit formula for the second partial derivatives of the inverse coordinate map `Ψ` at `Φ ξ`
in terms of first derivatives of `Ψ` and second derivatives of `Φ`. -/
theorem partialDeriv_second_inv
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 2 Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (i α β : Fin D) :
    partialDeriv β (partialDeriv α (fun z ↦ Ψ z i)) (Φ ξ) =
      -∑ j : Fin D, ∑ k : Fin D, ∑ γ : Fin D,
        partialDeriv γ (fun z ↦ Ψ z i) (Φ ξ) *
          partialDeriv k (partialDeriv j (fun y ↦ Φ y γ)) ξ *
          partialDeriv α (fun z ↦ Ψ z j) (Φ ξ) *
          partialDeriv β (fun z ↦ Ψ z k) (Φ ξ) := by
  have hΦ_diff : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by norm_num)
  have hΨ_diff : DifferentiableAt ℝ Ψ (Φ ξ) := hΨ.differentiableAt (by norm_num)
  have hΨ_pd_diff : DifferentiableAt ℝ (partialDeriv α (fun z ↦ Ψ z i)) (Φ ξ) :=
    differentiableAt_partialDeriv (coordProj_contDiffAt hΨ i) α
  -- Invert the chain rule `∂_k (∂_α Ψ^i ∘ Φ) = ∑_δ (∂_δ ∂_α Ψ^i)(Φ ξ) ∂_k Φ^δ(ξ)` by contracting
  -- with `∂_β Ψ^k(Φ ξ)`.
  have hchain :
      ∑ k : Fin D, partialDeriv k (fun y ↦ partialDeriv α (fun z ↦ Ψ z i) (Φ y)) ξ *
          partialDeriv β (fun z ↦ Ψ z k) (Φ ξ) =
        partialDeriv β (partialDeriv α (fun z ↦ Ψ z i)) (Φ ξ) := by
    calc ∑ k : Fin D, partialDeriv k (fun y ↦ partialDeriv α (fun z ↦ Ψ z i) (Φ y)) ξ *
            partialDeriv β (fun z ↦ Ψ z k) (Φ ξ)
        = ∑ k : Fin D, (∑ δ : Fin D, partialDeriv δ (partialDeriv α (fun z ↦ Ψ z i)) (Φ ξ) *
            partialDeriv k (fun y ↦ Φ y δ) ξ) * partialDeriv β (fun z ↦ Ψ z k) (Φ ξ) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [partialDeriv_comp hΨ_pd_diff hΦ_diff k]
      _ = ∑ δ : Fin D, partialDeriv δ (partialDeriv α (fun z ↦ Ψ z i)) (Φ ξ) *
            ∑ k : Fin D, partialDeriv k (fun y ↦ Φ y δ) ξ *
              partialDeriv β (fun z ↦ Ψ z k) (Φ ξ) := by
          simp_rw [Finset.sum_mul, mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [Finset.mul_sum]
      _ = ∑ δ : Fin D, partialDeriv δ (partialDeriv α (fun z ↦ Ψ z i)) (Φ ξ) *
            (if δ = β then 1 else 0) := by
          refine Finset.sum_congr rfl fun δ _ ↦ ?_
          rw [sum_partialDeriv_fwd_mul_inv hΨ_diff hΦ_diff hΨΦ δ β]
      _ = partialDeriv β (partialDeriv α (fun z ↦ Ψ z i)) (Φ ξ) := by
          simp
  rw [← hchain]
  simp_rw [partialDeriv_inv_jacobian_entry hΦ hΨ hΨΦ i α, neg_mul, Finset.sum_neg_distrib,
    Finset.sum_mul]
  congr 1
  exact Finset.sum_comm

end InverseSecondDeriv

/-! ### The metric (Piola) identity -/

section PiolaIdentity

variable {D : ℕ}

/-- **The metric (Piola) identity in adjugate form**: for any `C²` map `Φ` at `ξ`, every column
of `(jacobianMatrix Φ y).adjugate` is divergence-free at `ξ`. No invertibility is required. -/
theorem piola_identity_adjugate
    {Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (α : Fin D) :
    ∑ i : Fin D, partialDeriv i (fun y ↦ (jacobianMatrix Φ y).adjugate i α) ξ = 0 := by
  have hA : ∀ k l : Fin D, DifferentiableAt ℝ (fun y ↦ (jacobianMatrix Φ y)ᵀ k l) ξ := fun k l ↦
    differentiableAt_jacobianMatrix_entry hΦ l k
  have hcomm : ∀ j k l : Fin D,
      fderiv ℝ (fun y ↦ (jacobianMatrix Φ y)ᵀ k l) ξ (EuclideanSpace.single j 1) =
        fderiv ℝ (fun y ↦ (jacobianMatrix Φ y)ᵀ j l) ξ (EuclideanSpace.single k 1) := by
    intro j k l
    have h1 : (fun y ↦ (jacobianMatrix Φ y)ᵀ k l) = partialDeriv k (fun y ↦ Φ y l) := rfl
    have h2 : (fun y ↦ (jacobianMatrix Φ y)ᵀ j l) = partialDeriv j (fun y ↦ Φ y l) := rfl
    rw [h1, h2, ← partialDeriv_eq_fderiv, ← partialDeriv_eq_fderiv]
    exact partialDeriv_comm (coordProj_contDiffAt hΦ l) j k
  have hpiola := Matrix.sum_fderiv_adjugate_eq_zero_of_comm
    (fun y ↦ (jacobianMatrix Φ y)ᵀ) (fun i ↦ EuclideanSpace.single i 1) ξ hA hcomm α
  refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hpiola
  rw [partialDeriv_eq_fderiv]
  have hfn : (fun y ↦ (jacobianMatrix Φ y).adjugate i α) =
      fun y ↦ (jacobianMatrix Φ y)ᵀ.adjugate α i := by
    funext y
    exact congrFun (congrFun (Matrix.adjugate_transpose (jacobianMatrix Φ y)) α) i
  rw [hfn]

/-- **The metric (Piola) identity**: for a local diffeomorphism `(Φ, Ψ)` with `Φ` `C²` at `ξ` and
`Ψ` `C¹` at `Φ ξ`, `∑_i ∂_i (J_Φ(y) · ∂_α Ψ^i(Φ y)) = 0` at `ξ`. -/
theorem piola_identity
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 1 Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (α : Fin D) :
    ∑ i : Fin D, partialDeriv i
      (fun y ↦ jacobianDet Φ y * partialDeriv α (fun x ↦ Ψ x i) (Φ y)) ξ = 0 := by
  have hΦ_diff : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by norm_num)
  have hΦ_ev : ∀ᶠ y in nhds ξ, DifferentiableAt ℝ Φ y :=
    (hΦ.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hΨ_ev : ∀ᶠ y in nhds ξ, DifferentiableAt ℝ Ψ (Φ y) :=
    hΦ_diff.continuousAt.eventually
      ((hΨ.eventually (by norm_num)).mono fun _ hz ↦ hz.differentiableAt (by norm_num))
  have hcongr : ∀ i : Fin D,
      (fun y ↦ jacobianDet Φ y * partialDeriv α (fun x ↦ Ψ x i) (Φ y)) =ᶠ[nhds ξ]
        fun y ↦ (jacobianMatrix Φ y).adjugate i α := by
    intro i
    filter_upwards [hΨ_ev, hΦ_ev, hΨΦ.eventually_nhds] with y hyΨ hyΦ hyΨΦ
    have hadj := congrFun (congrFun (adjugate_jacobianMatrix_eq hyΨ hyΦ hyΨΦ) i) α
    simpa [Matrix.smul_apply, smul_eq_mul, jacobianMatrix_apply] using hadj.symm
  refine (Finset.sum_congr rfl fun i _ ↦ partialDeriv_congr_eventuallyEq (hcongr i) i).trans ?_
  exact piola_identity_adjugate hΦ α

/-- Expanded product-rule form of the metric (Piola) identity for a `C²` local diffeomorphism. -/
theorem piola_identity_expanded
    {Φ Ψ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {ξ : EuclideanSpace ℝ (Fin D)}
    (hΦ : ContDiffAt ℝ 2 Φ ξ) (hΨ : ContDiffAt ℝ 2 Ψ (Φ ξ))
    (hΨΦ : ∀ᶠ y in nhds ξ, Ψ (Φ y) = y) (α : Fin D) :
    ∑ i : Fin D,
      (partialDeriv i (jacobianDet Φ) ξ * partialDeriv α (fun x ↦ Ψ x i) (Φ ξ) +
        jacobianDet Φ ξ * partialDeriv i (fun y ↦ partialDeriv α (fun x ↦ Ψ x i) (Φ y)) ξ) = 0 := by
  have hΦ_diff : DifferentiableAt ℝ Φ ξ := hΦ.differentiableAt (by norm_num)
  have hJ_diff : DifferentiableAt ℝ (jacobianDet Φ) ξ := differentiableAt_jacobianDet hΦ
  have hΨ_comp_diff : ∀ i : Fin D,
      DifferentiableAt ℝ (fun y ↦ partialDeriv α (fun x ↦ Ψ x i) (Φ y)) ξ := fun i ↦
    (differentiableAt_partialDeriv (coordProj_contDiffAt hΨ i) α).comp ξ hΦ_diff
  refine (Finset.sum_congr rfl fun i _ ↦
    (partialDeriv_mul hJ_diff (hΨ_comp_diff i) i).symm).trans ?_
  exact piola_identity hΦ (hΨ.of_le (by norm_num)) hΨΦ α

end PiolaIdentity

/-! ### Concrete non-vacuity witnesses -/

section Witnesses

/-- The identity map on `EuclideanSpace ℝ (Fin D)` satisfies the Piola identity trivially with
unit Jacobian determinant. -/
theorem piola_identity_id {D : ℕ} (ξ : EuclideanSpace ℝ (Fin D)) (α : Fin D) :
    ∑ i : Fin D, partialDeriv i
      (fun y ↦ jacobianDet id y * partialDeriv α (fun x ↦ (id x) i) (id y)) ξ = 0 :=
  piola_identity contDiff_id.contDiffAt contDiff_id.contDiffAt
    (Filter.Eventually.of_forall fun _ ↦ rfl) α

/-- A linear shear-and-scaling diffeomorphism `(x₀, x₁) ↦ (2 x₀ + 3 x₁, 5 x₁)` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def shearScaleMap :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ (2 * x 0 + 3 * x 1) • EuclideanSpace.single 0 1 +
    (5 * x 1) • EuclideanSpace.single 1 1

/-- The explicit inverse `(y₀, y₁) ↦ (y₀ / 2 - 3 y₁ / 10, y₁ / 5)` of `shearScaleMap`. -/
noncomputable def shearScaleInv :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun y ↦ (y 0 / 2 - 3 * y 1 / 10) • EuclideanSpace.single 0 1 +
    (y 1 / 5) • EuclideanSpace.single 1 1

@[simp]
theorem shearScaleMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    shearScaleMap x 0 = 2 * x 0 + 3 * x 1 := by
  simp [shearScaleMap]

@[simp]
theorem shearScaleMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    shearScaleMap x 1 = 5 * x 1 := by
  simp [shearScaleMap]

@[simp]
theorem shearScaleInv_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    shearScaleInv y 0 = y 0 / 2 - 3 * y 1 / 10 := by
  simp [shearScaleInv]

@[simp]
theorem shearScaleInv_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    shearScaleInv y 1 = y 1 / 5 := by
  simp [shearScaleInv]

/-- `shearScaleInv` is a global left inverse of `shearScaleMap`. -/
theorem shearScaleInv_comp_map (x : EuclideanSpace ℝ (Fin 2)) :
    shearScaleInv (shearScaleMap x) = x := by
  ext i
  fin_cases i
  · simp; ring
  · simp

/-- `shearScaleMap` is `C²` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_shearScaleMap : ContDiff ℝ 2 shearScaleMap := by
  unfold shearScaleMap
  have h0 : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (coordProj (D := 2) 0).contDiff
  have h1 : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (coordProj (D := 2) 1).contDiff
  exact (((contDiff_const.mul h0).add (contDiff_const.mul h1)).smul contDiff_const).add
    ((contDiff_const.mul h1).smul contDiff_const)

/-- `shearScaleInv` is `C²` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_shearScaleInv : ContDiff ℝ 2 shearScaleInv := by
  unfold shearScaleInv
  have h0 : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 :=
    (coordProj (D := 2) 0).contDiff
  have h1 : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 :=
    (coordProj (D := 2) 1).contDiff
  exact (((h0.div_const 2).sub ((contDiff_const.mul h1).div_const 10)).smul contDiff_const).add
    ((h1.div_const 5).smul contDiff_const)

/-- The linear shear-and-scaling diffeomorphism has constant Jacobian determinant `10`. -/
theorem jacobianDet_shearScaleMap (ξ : EuclideanSpace ℝ (Fin 2)) :
    jacobianDet shearScaleMap ξ = 10 := by
  have hd0 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0) ξ :=
    (coordProj (D := 2) 0).differentiableAt
  have hd1 : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) ξ :=
    (coordProj (D := 2) 1).differentiableAt
  have h00 : jacobianMatrix shearScaleMap ξ 0 0 = 2 := by
    simp only [jacobianMatrix_apply, shearScaleMap_apply_zero]
    rw [partialDeriv_add (hd0.const_mul 2) (hd1.const_mul 3) 0,
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord, partialDeriv_coord]
    norm_num
  have h01 : jacobianMatrix shearScaleMap ξ 0 1 = 3 := by
    simp only [jacobianMatrix_apply, shearScaleMap_apply_zero]
    rw [partialDeriv_add (hd0.const_mul 2) (hd1.const_mul 3) 1,
      partialDeriv_const_mul, partialDeriv_const_mul, partialDeriv_coord, partialDeriv_coord]
    norm_num
  have h10 : jacobianMatrix shearScaleMap ξ 1 0 = 0 := by
    simp only [jacobianMatrix_apply, shearScaleMap_apply_one]
    rw [partialDeriv_const_mul, partialDeriv_coord]
    norm_num
  have h11 : jacobianMatrix shearScaleMap ξ 1 1 = 5 := by
    simp only [jacobianMatrix_apply, shearScaleMap_apply_one]
    rw [partialDeriv_const_mul, partialDeriv_coord]
    norm_num
  rw [jacobianDet_eq_det, Matrix.det_fin_two, h00, h01, h10, h11]
  norm_num

/-- The inverse linear shear-and-scaling diffeomorphism has Jacobian determinant `1 / 10`. -/
theorem jacobianDet_shearScaleInv (ξ : EuclideanSpace ℝ (Fin 2)) :
    jacobianDet shearScaleInv (shearScaleMap ξ) = 1 / 10 := by
  rw [jacobianDet_inv_eq (contDiff_shearScaleInv.contDiffAt.differentiableAt (by norm_num))
    (contDiff_shearScaleMap.contDiffAt.differentiableAt (by norm_num))
    (Filter.Eventually.of_forall shearScaleInv_comp_map),
    jacobianDet_shearScaleMap ξ, one_div]

/-- A nonlinear `C²` shear diffeomorphism `(x₀, x₁) ↦ (2 x₀ + x₁², 3 x₁)` on
`EuclideanSpace ℝ (Fin 2)` with non-constant Jacobian and nonzero second derivatives. -/
noncomputable def nonlinearShearMap :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun x ↦ (2 * x 0 + (x 1) ^ 2) • EuclideanSpace.single 0 1 +
    (3 * x 1) • EuclideanSpace.single 1 1

/-- The explicit inverse `(y₀, y₁) ↦ ((y₀ - (y₁ / 3)²) / 2, y₁ / 3)` of `nonlinearShearMap`. -/
noncomputable def nonlinearShearInv :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun y ↦ ((y 0 - (y 1 / 3) ^ 2) / 2) • EuclideanSpace.single 0 1 +
    (y 1 / 3) • EuclideanSpace.single 1 1

@[simp]
theorem nonlinearShearMap_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearShearMap x 0 = 2 * x 0 + (x 1) ^ 2 := by
  simp [nonlinearShearMap]

@[simp]
theorem nonlinearShearMap_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearShearMap x 1 = 3 * x 1 := by
  simp [nonlinearShearMap]

@[simp]
theorem nonlinearShearInv_apply_zero (y : EuclideanSpace ℝ (Fin 2)) :
    nonlinearShearInv y 0 = (y 0 - (y 1 / 3) ^ 2) / 2 := by
  simp [nonlinearShearInv]

@[simp]
theorem nonlinearShearInv_apply_one (y : EuclideanSpace ℝ (Fin 2)) :
    nonlinearShearInv y 1 = y 1 / 3 := by
  simp [nonlinearShearInv]

/-- `nonlinearShearInv` is a global left inverse of `nonlinearShearMap`. -/
theorem nonlinearShearInv_comp_map (x : EuclideanSpace ℝ (Fin 2)) :
    nonlinearShearInv (nonlinearShearMap x) = x := by
  ext i
  fin_cases i <;> simp

/-- `nonlinearShearMap` is `C²` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_nonlinearShearMap : ContDiff ℝ 2 nonlinearShearMap := by
  unfold nonlinearShearMap
  have h0 : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 :=
    (coordProj (D := 2) 0).contDiff
  have h1 : ContDiff ℝ 2 fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 :=
    (coordProj (D := 2) 1).contDiff
  exact (((contDiff_const.mul h0).add (h1.pow 2)).smul contDiff_const).add
    ((contDiff_const.mul h1).smul contDiff_const)

/-- `nonlinearShearInv` is `C²` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem contDiff_nonlinearShearInv : ContDiff ℝ 2 nonlinearShearInv := by
  unfold nonlinearShearInv
  have h0 : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 :=
    (coordProj (D := 2) 0).contDiff
  have h1 : ContDiff ℝ 2 fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 :=
    (coordProj (D := 2) 1).contDiff
  exact (((h0.sub ((h1.div_const 3).pow 2)).div_const 2).smul contDiff_const).add
    ((h1.div_const 3).smul contDiff_const)

/-- The nonlinear shear diffeomorphism satisfies the Piola identity at every point of `ℝ²`. -/
theorem piola_identity_nonlinearShearMap (ξ : EuclideanSpace ℝ (Fin 2)) (α : Fin 2) :
    ∑ i : Fin 2, partialDeriv i
      (fun y ↦ jacobianDet nonlinearShearMap y *
        partialDeriv α (fun x ↦ nonlinearShearInv x i) (nonlinearShearMap y)) ξ = 0 :=
  piola_identity contDiff_nonlinearShearMap.contDiffAt
    (contDiff_nonlinearShearInv.contDiffAt.of_le (by norm_num))
    (Filter.Eventually.of_forall nonlinearShearInv_comp_map) α

/-- Non-vacuity witness showing the nonlinear shear has nonzero second partial derivative
`∂₁ ∂₁ Φ⁰ = 2 ≠ 0`. -/
theorem partialDeriv_second_nonlinearShearMap_ne_zero (ξ : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 1 (partialDeriv 1 (fun y ↦ nonlinearShearMap y 0)) ξ = 2 := by
  have hfirst : partialDeriv 1 (fun y ↦ nonlinearShearMap y 0) = fun y ↦ 2 * y 1 := by
    funext y
    have hd0 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) y :=
      (coordProj (D := 2) 0).differentiableAt
    have hd1 : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) y :=
      (coordProj (D := 2) 1).differentiableAt
    simp only [nonlinearShearMap_apply_zero]
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ 2 * z 0 + (z 1) ^ 2) =
      fun z ↦ 2 * z 0 + z 1 * z 1 from by funext z; ring]
    rw [partialDeriv_add (hd0.const_mul 2) (hd1.fun_mul hd1) 1,
      partialDeriv_const_mul, partialDeriv_coord, partialDeriv_mul hd1 hd1 1,
      partialDeriv_coord]
    simp only [Fin.zero_ne_one, ↓reduceIte, mul_zero, zero_add, one_mul, mul_one]
    ring
  rw [hfirst, partialDeriv_const_mul, partialDeriv_coord]
  norm_num

end Witnesses

end PaperLib.Curvilinear

end
