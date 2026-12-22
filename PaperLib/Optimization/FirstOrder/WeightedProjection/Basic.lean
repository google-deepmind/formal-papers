/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Analysis.Convex.Strong
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.Optimization.FirstOrder.BregmanIteration
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Matrix-Weighted Euclidean Norms, Weighted Projections, and Preconditioned Gradient Steps

Optimization infrastructure for matrix-weighted Euclidean geometry, positive-definite weighted
metric projections, strong convexity first-order equivalences, and preconditioned mirror / adaptive
gradient inequalities on real Euclidean spaces `EuclideanSpace ℝ ι`:

1. **Matrix-weighted inner product and squared norm** (`PaperLib.Optimization.weightedInner`,
   `PaperLib.Optimization.weightedNormSq`): bilinear, symmetric, Loewner-monotone, and
   inverse-cancellation identities for `⟪x, y⟫_A = ⟪x, A.toEuclideanLin y⟫_ℝ` and
   `‖x‖_A^2 = ⟪x, A.toEuclideanLin x⟫_ℝ`.
2. **Matrix-weighted Euclidean projection** (`PaperLib.Optimization.weightedProj`):
   proof-irrelevant projection `Π_C^A(u) = arg min_{x ∈ C} ‖u - x‖_A^2` onto a nonempty closed
   convex set `C` for positive-definite `A`, constructed via the symmetric square root `CFC.sqrt A`
   and `exists_norm_eq_iInf_of_complete_convex`, together with feasibility, minimality, variational
   inequality characterization, fixed-point identity, Pythagorean inequality, non-expansiveness, and
   the preconditioned gradient one-step inequality
   `PaperLib.Optimization.weightedProj_preconditioned_grad_step_ineq`.
3. **First-order strong convexity equivalence and exponential quadratic bound**: exact equivalence
   between `StrongConvexOn C m f` and the first-order paraboloid condition for functions admitting
   gradients within `C` (`PaperLib.Optimization.strongConvexOn_iff_hasGradientWithinAt`), plus the
   scalar exponential bound `Real.exp (z - z ^ 2) ≤ 1 + z` for `z ≥ -1 / 2`
   (`PaperLib.Optimization.exp_sub_sq_le_one_add`).
4. **Sharpness counterexamples**: counterexamples for non-convex sets, indefinite matrices, and
   `z < -1 / 2`, plus a private non-vacuity witness for a non-diagonal positive-definite matrix on
   `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `PaperLib.Optimization.weightedInner`, `PaperLib.Optimization.weightedNormSq`,
  `PaperLib.Optimization.weightedInner_def`, `PaperLib.Optimization.weightedNormSq_def`,
  `PaperLib.Optimization.weightedNormSq_eq_sum`, `PaperLib.Optimization.weightedNormSq_diagonal`,
  `PaperLib.Optimization.weightedInner_symm`, `PaperLib.Optimization.weightedNormSq_nonneg`,
  `PaperLib.Optimization.weightedNormSq_pos`, `PaperLib.Optimization.weightedNormSq_le_of_le`,
  `PaperLib.Optimization.weightedInner_inv_cancel_right`,
  `PaperLib.Optimization.weightedNormSq_inv_mulVec`.
- `PaperLib.Optimization.weightedProj`, `PaperLib.Optimization.weightedProj_def`,
  `PaperLib.Optimization.weightedProj_mem`,
  `PaperLib.Optimization.weightedNormSq_sub_weightedProj_le`,
  `PaperLib.Optimization.eq_weightedProj_iff`, `PaperLib.Optimization.eq_weightedProj_of_isMinOn`,
  `PaperLib.Optimization.weightedProj_eq_self`,
  `PaperLib.Optimization.weightedNormSq_weightedProj_sub_add_le`,
  `PaperLib.Optimization.weightedNormSq_weightedProj_sub_le`,
  `PaperLib.Optimization.weightedProj_preconditioned_grad_step_ineq`.
- `PaperLib.Optimization.strongConvexOn_iff_hasGradientWithinAt`,
  `PaperLib.Optimization.exp_sub_sq_le_one_add`.
- `PaperLib.Optimization.exists_not_weightedProj_nonexpansive_of_nonconvex`,
  `PaperLib.Optimization.exists_not_weightedProj_nonexpansive_of_not_posDef`,
  `PaperLib.Optimization.exists_not_exp_sub_sq_le_one_add_of_lt_neg_half`.

## References

* Deepak Gouda, Hassan Naveed, Salil Kamath, *Parameter-free version of Adaptive Gradient
  Methods for Strongly-Convex Functions*, arXiv:2306.06613 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Filter Matrix Set
open scoped InnerProductSpace MatrixOrder Topology

namespace PaperLib.Optimization

/-! ### Matrix-weighted inner product and squared norm -/

section WeightedNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Matrix-weighted inner product `⟪x, y⟫_A = ⟪x, A.toEuclideanLin y⟫_ℝ` on
`EuclideanSpace ℝ ι`. -/
noncomputable def weightedInner (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, A.toEuclideanLin y⟫_ℝ

/-- Definitional unfolding of `PaperLib.Optimization.weightedInner`. -/
theorem weightedInner_def (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner A x y = ⟪x, A.toEuclideanLin y⟫_ℝ := by
  rfl

/-- Matrix-weighted squared norm `‖x‖_A^2 = ⟪x, A.toEuclideanLin x⟫_ℝ` on
`EuclideanSpace ℝ ι`. -/
noncomputable def weightedNormSq (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, A.toEuclideanLin x⟫_ℝ

/-- Definitional unfolding of `PaperLib.Optimization.weightedNormSq`. -/
theorem weightedNormSq_def (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq A x = ⟪x, A.toEuclideanLin x⟫_ℝ := by
  rfl

/-- Relation between `weightedNormSq` and `weightedInner`. -/
theorem weightedNormSq_eq_weightedInner (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq A x = weightedInner A x x := by
  rfl

/-- Coordinate-sum formula `‖x‖_A^2 = ∑ i, ∑ j, A i j * x i * x j`. -/
theorem weightedNormSq_eq_sum (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq A x = ∑ i : ι, ∑ j : ι, A i j * x i * x j := by
  simp only [weightedNormSq_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Coordinate-sum formula `⟪x, y⟫_A = ∑ i, ∑ j, A i j * x i * y j`. -/
theorem weightedInner_eq_sum (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner A x y = ∑ i : ι, ∑ j : ι, A i j * x i * y j := by
  simp only [weightedInner_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Diagonal formula for `weightedNormSq`: `‖x‖_{diag d}^2 = ∑ i, d i * (x i) ^ 2`. -/
@[simp, grind =]
theorem weightedNormSq_diagonal (d : ι → ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq (diagonal d) x = ∑ i : ι, d i * (x i) ^ 2 := by
  rw [weightedNormSq_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ring

/-- Diagonal formula for `weightedInner`: `⟪x, y⟫_{diag d} = ∑ i, d i * x i * y i`. -/
@[simp, grind =]
theorem weightedInner_diagonal (d : ι → ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner (diagonal d) x y = ∑ i : ι, d i * x i * y i := by
  rw [weightedInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Identity-matrix weighted squared norm equals the standard squared Euclidean norm. -/
@[simp, grind =]
theorem weightedNormSq_one (x : EuclideanSpace ℝ ι) :
    weightedNormSq (1 : Matrix ι ι ℝ) x = ‖x‖ ^ 2 := by
  simp [weightedNormSq_def]

/-- Zero-matrix weighted squared norm vanishes identically. -/
@[simp, grind =]
theorem weightedNormSq_zero_matrix (x : EuclideanSpace ℝ ι) :
    weightedNormSq (0 : Matrix ι ι ℝ) x = 0 := by
  simp [weightedNormSq_def]

/-- Zero-vector weighted squared norm vanishes. -/
@[simp, grind =]
theorem weightedNormSq_zero (A : Matrix ι ι ℝ) :
    weightedNormSq A 0 = 0 := by
  simp [weightedNormSq_def]

@[simp]
theorem weightedInner_zero_left (A : Matrix ι ι ℝ) (y : EuclideanSpace ℝ ι) :
    weightedInner A 0 y = 0 := by
  simp [weightedInner_def]

@[simp]
theorem weightedInner_zero_right (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedInner A x 0 = 0 := by
  simp [weightedInner_def]

theorem weightedInner_add_left (A : Matrix ι ι ℝ) (x₁ x₂ y : EuclideanSpace ℝ ι) :
    weightedInner A (x₁ + x₂) y = weightedInner A x₁ y + weightedInner A x₂ y := by
  simp [weightedInner_def, inner_add_left]

theorem weightedInner_add_right (A : Matrix ι ι ℝ) (x y₁ y₂ : EuclideanSpace ℝ ι) :
    weightedInner A x (y₁ + y₂) = weightedInner A x y₁ + weightedInner A x y₂ := by
  simp [weightedInner_def, inner_add_right]

theorem weightedInner_sub_left (A : Matrix ι ι ℝ) (x₁ x₂ y : EuclideanSpace ℝ ι) :
    weightedInner A (x₁ - x₂) y = weightedInner A x₁ y - weightedInner A x₂ y := by
  simp [weightedInner_def, inner_sub_left]

theorem weightedInner_sub_right (A : Matrix ι ι ℝ) (x y₁ y₂ : EuclideanSpace ℝ ι) :
    weightedInner A x (y₁ - y₂) = weightedInner A x y₁ - weightedInner A x y₂ := by
  simp [weightedInner_def, inner_sub_right]

theorem weightedInner_smul_left (A : Matrix ι ι ℝ) (c : ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner A (c • x) y = c * weightedInner A x y := by
  simp [weightedInner_def, real_inner_smul_left]

theorem weightedInner_smul_right (A : Matrix ι ι ℝ) (c : ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner A x (c • y) = c * weightedInner A x y := by
  simp [weightedInner_def, real_inner_smul_right]

theorem weightedInner_neg_left (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner A (-x) y = -weightedInner A x y := by
  simp [weightedInner_def]

theorem weightedInner_neg_right (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    weightedInner A x (-y) = -weightedInner A x y := by
  simp [weightedInner_def]

/-- Symmetry of `weightedInner` when `Aᵀ = A`. -/
theorem weightedInner_symm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (x y : EuclideanSpace ℝ ι) :
    weightedInner A x y = weightedInner A y x := by
  rw [weightedInner_def, weightedInner_def, real_inner_comm]
  have hadj := _root_.Optimization.isAdjointPair_toEuclideanLin_transpose A y x
  rw [hA] at hadj
  exact hadj

/-- Symmetry of `weightedInner` for positive semidefinite real matrices. -/
theorem weightedInner_symm_of_posSemidef {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (x y : EuclideanSpace ℝ ι) :
    weightedInner A x y = weightedInner A y x :=
  weightedInner_symm (by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq) x y

/-- Negation invariance of `weightedNormSq`. -/
@[simp]
theorem weightedNormSq_neg (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq A (-x) = weightedNormSq A x := by
  simp [weightedNormSq_def]

/-- Quadratic scaling of `weightedNormSq`. -/
theorem weightedNormSq_smul (A : Matrix ι ι ℝ) (c : ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq A (c • x) = c ^ 2 * weightedNormSq A x := by
  simp only [weightedNormSq_def, map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

/-- Expansion of `‖x - y‖_A^2` for symmetric matrices `Aᵀ = A`. -/
theorem weightedNormSq_sub_eq {A : Matrix ι ι ℝ} (hA : Aᵀ = A)
    (x y : EuclideanSpace ℝ ι) :
    weightedNormSq A (x - y) =
      weightedNormSq A x - 2 * weightedInner A x y + weightedNormSq A y := by
  rw [weightedNormSq_eq_weightedInner, weightedInner_sub_left, weightedInner_sub_right,
    weightedInner_sub_right, ← weightedNormSq_eq_weightedInner, ← weightedNormSq_eq_weightedInner,
    weightedInner_symm hA y x]
  ring

/-- Expansion of `‖x + y‖_A^2` for symmetric matrices `Aᵀ = A`. -/
theorem weightedNormSq_add_eq {A : Matrix ι ι ℝ} (hA : Aᵀ = A)
    (x y : EuclideanSpace ℝ ι) :
    weightedNormSq A (x + y) =
      weightedNormSq A x + 2 * weightedInner A x y + weightedNormSq A y := by
  simpa [sub_neg_eq_add, weightedInner_neg_right, weightedNormSq_neg] using
    weightedNormSq_sub_eq hA x (-y)

/-- Additivity of `weightedNormSq` in the matrix argument. -/
theorem weightedNormSq_add_matrix (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq (A + B) x = weightedNormSq A x + weightedNormSq B x := by
  simp only [weightedNormSq_eq_sum, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

/-- Subtraction of `weightedNormSq` in the matrix argument. -/
theorem weightedNormSq_sub_matrix (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq (A - B) x = weightedNormSq A x - weightedNormSq B x := by
  simp only [weightedNormSq_eq_sum, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar multiplication of `weightedNormSq` in the matrix argument. -/
theorem weightedNormSq_smul_matrix (c : ℝ) (A : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    weightedNormSq (c • A) x = c * weightedNormSq A x := by
  simp only [weightedNormSq_eq_sum, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Nonnegativity of `‖x‖_A^2` for positive semidefinite matrices `A`. -/
theorem weightedNormSq_nonneg {A : Matrix ι ι ℝ} (hA : A.PosSemidef)
    (x : EuclideanSpace ℝ ι) :
    0 ≤ weightedNormSq A x := by
  rw [weightedNormSq_def, real_inner_comm]
  have h := hA.re_dotProduct_nonneg x.ofLp
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    RCLike.re_to_real, star_trivial, dotProduct] using h

/-- Strict positivity of `‖x‖_A^2` for positive definite matrices `A` and nonzero vectors `x`. -/
theorem weightedNormSq_pos {A : Matrix ι ι ℝ} (hA : A.PosDef)
    {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < weightedNormSq A x := by
  rw [weightedNormSq_def, real_inner_comm]
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  have h := hA.re_dotProduct_pos hx'
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    RCLike.re_to_real, star_trivial, dotProduct] using h

/-- Loewner order monotonicity of `weightedNormSq`: if `A ≤ B`, then `‖x‖_A^2 ≤ ‖x‖_B^2`. -/
theorem weightedNormSq_le_of_le {A B : Matrix ι ι ℝ} (hAB : A ≤ B)
    (x : EuclideanSpace ℝ ι) :
    weightedNormSq A x ≤ weightedNormSq B x := by
  have hpsd : (B - A).PosSemidef := Matrix.LE.le.posSemidef (sub_nonneg.mpr hAB)
  have hnn := weightedNormSq_nonneg hpsd x
  rw [weightedNormSq_sub_matrix] at hnn
  linarith

/-- Inverse matrix cancellation in the right slot of `weightedInner`. -/
theorem weightedInner_inv_cancel_right {A : Matrix ι ι ℝ} (hA : IsUnit A.det)
    (x y : EuclideanSpace ℝ ι) :
    weightedInner A x (A⁻¹.toEuclideanLin y) = ⟪x, y⟫_ℝ := by
  rw [weightedInner_def]
  congr 1
  rw [← Matrix.toEuclideanCLM_apply, ← Matrix.toEuclideanCLM_apply]
  exact Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply (isUnit_iff_ne_zero.mp hA) y

/-- Quadratic form identity `‖A⁻¹ y‖_A^2 = ⟪y, A⁻¹ y⟫_ℝ` for invertible symmetric matrices. -/
theorem weightedNormSq_inv_mulVec {A : Matrix ι ι ℝ} (hA : IsUnit A.det) (hSym : Aᵀ = A)
    (y : EuclideanSpace ℝ ι) :
    weightedNormSq A (A⁻¹.toEuclideanLin y) = ⟪y, A⁻¹.toEuclideanLin y⟫_ℝ := by
  rw [weightedNormSq_eq_weightedInner, weightedInner_symm hSym,
    weightedInner_inv_cancel_right hA, real_inner_comm]

end WeightedNorm

/-! ### Matrix-weighted Euclidean projection and preconditioned gradient inequality -/

section WeightedProjection

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma posDef_sqrt_det_ne_zero {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    (CFC.sqrt A).det ≠ 0 := by
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  intro hdet
  have hpos := hA.det_pos
  rw [← hsq, Matrix.det_mul, hdet, mul_zero] at hpos
  exact lt_irrefl 0 hpos

private lemma inner_sqrtCLE {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x y : EuclideanSpace ℝ ι) :
    ⟪(CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA) x,
      (CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA) y⟫_ℝ = weightedInner A x y := by
  simp only [Matrix.toEuclideanCLE_apply]
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  have hh : (CFC.sqrt A)ᴴ = CFC.sqrt A :=
    (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg A)).isHermitian.eq
  have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hcomp :
      (CFC.sqrt A)ᴴ.toEuclideanLin ((CFC.sqrt A).toEuclideanLin y) = A.toEuclideanLin y := by
    rw [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hh, hsq]
  rw [hcomp, weightedInner_def]

private lemma norm_sq_sqrtCLE {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (x : EuclideanSpace ℝ ι) :
    ‖(CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA) x‖ ^ 2 = weightedNormSq A x := by
  rw [← real_inner_self_eq_norm_sq, inner_sqrtCLE hA x x, weightedNormSq_eq_weightedInner]

private lemma image_sqrtCLE_nonempty {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hC : C.Nonempty) (hA : A.PosDef) :
    ((CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA) '' C).Nonempty :=
  hC.image _

private lemma image_sqrtCLE_isClosed {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hC : IsClosed C) (hA : A.PosDef) :
    IsClosed ((CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA) '' C) :=
  ((CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA)).toHomeomorph.isClosedMap C hC

private lemma image_sqrtCLE_convex {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hC : Convex ℝ C) (hA : A.PosDef) :
    Convex ℝ ((CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA) '' C) :=
  hC.linear_image ((CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA)).toLinearMap

/-- Matrix-weighted Euclidean projection `Π_C^A(u) = arg min_{x ∈ C} ‖u - x‖_A^2` onto `C`,
defined via the symmetric matrix square root `CFC.sqrt A` and Hilbert projection whenever
`C` is nonempty, closed, and convex and `A` is positive definite, and defaulting to `u`
otherwise. -/
noncomputable def weightedProj (C : Set (EuclideanSpace ℝ ι)) (A : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  @dite (EuclideanSpace ℝ ι) (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosDef)
    (Classical.propDecidable _)
    (fun h ↦
      let hdet : (CFC.sqrt A).det ≠ 0 := by
        have hsq : CFC.sqrt A * CFC.sqrt A = A :=
          CFC.sqrt_mul_sqrt_self A h.2.2.2.posSemidef.nonneg
        intro hd
        have hpos := h.2.2.2.det_pos
        rw [← hsq, Matrix.det_mul, hd, mul_zero] at hpos
        exact lt_irrefl 0 hpos
      let T := (CFC.sqrt A).toEuclideanCLE hdet
      T.symm (exists_norm_eq_iInf_of_complete_convex (h.1.image T)
        (T.toHomeomorph.isClosedMap C h.2.1).isComplete
        (h.2.2.1.linear_image T.toLinearMap) (T u)).choose)
    (fun _ ↦ u)

/-- Definitional unfolding of `PaperLib.Optimization.weightedProj`. -/
theorem weightedProj_def (C : Set (EuclideanSpace ℝ ι)) (A : Matrix ι ι ℝ)
    (u : EuclideanSpace ℝ ι) :
    weightedProj C A u =
      @dite (EuclideanSpace ℝ ι) (C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosDef)
        (Classical.propDecidable _)
        (fun h ↦
          let hdet : (CFC.sqrt A).det ≠ 0 := by
            have hsq : CFC.sqrt A * CFC.sqrt A = A :=
              CFC.sqrt_mul_sqrt_self A h.2.2.2.posSemidef.nonneg
            intro hd
            have hpos := h.2.2.2.det_pos
            rw [← hsq, Matrix.det_mul, hd, mul_zero] at hpos
            exact lt_irrefl 0 hpos
          let T := (CFC.sqrt A).toEuclideanCLE hdet
          T.symm (exists_norm_eq_iInf_of_complete_convex (h.1.image T)
            (T.toHomeomorph.isClosedMap C h.2.1).isComplete
            (h.2.2.1.linear_image T.toLinearMap) (T u)).choose)
        (fun _ ↦ u) := by
  rfl

private lemma weightedProj_eq_choose {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hA : A.PosDef)
    (u : EuclideanSpace ℝ ι) :
    weightedProj C A u =
      let T := (CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA)
      T.symm (exists_norm_eq_iInf_of_complete_convex (image_sqrtCLE_nonempty hC_ne hA)
        (image_sqrtCLE_isClosed hC_closed hA).isComplete
        (image_sqrtCLE_convex hC_conv hA) (T u)).choose := by
  have h : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosDef := ⟨hC_ne, hC_closed, hC_conv, hA⟩
  rw [weightedProj_def, dite_eq_left h]

/-- Feasibility of `weightedProj C A u`: when `C` is nonempty, closed, and convex and `A` is
positive definite, `weightedProj C A u ∈ C`. -/
theorem weightedProj_mem {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hA : A.PosDef)
    (u : EuclideanSpace ℝ ι) :
    weightedProj C A u ∈ C := by
  rw [weightedProj_eq_choose hC_ne hC_closed hC_conv hA]
  set T := (CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA)
  have hmem := (exists_norm_eq_iInf_of_complete_convex (image_sqrtCLE_nonempty hC_ne hA)
    (image_sqrtCLE_isClosed hC_closed hA).isComplete
    (image_sqrtCLE_convex hC_conv hA) (T u)).choose_spec.1
  rcases hmem with ⟨w, hw, hweq⟩
  dsimp only
  rw [← hweq, T.symm_apply_apply]
  exact hw

private lemma inner_sub_weightedProj_le_zero {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hA : A.PosDef)
    (u : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} (hy : y ∈ C) :
    weightedInner A (u - weightedProj C A u) (y - weightedProj C A u) ≤ 0 := by
  set T := (CFC.sqrt A).toEuclideanCLE (posDef_sqrt_det_ne_zero hA)
  set hex := exists_norm_eq_iInf_of_complete_convex (image_sqrtCLE_nonempty hC_ne hA)
    (image_sqrtCLE_isClosed hC_closed hA).isComplete (image_sqrtCLE_convex hC_conv hA) (T u)
  set p := hex.choose
  have hp_mem : p ∈ T '' C := hex.choose_spec.1
  have hp_inf : ‖T u - p‖ = ⨅ z : ↥(T '' C), ‖T u - z.val‖ := hex.choose_spec.2
  have hvi : ⟪T u - p, T y - p⟫_ℝ ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero (image_sqrtCLE_convex hC_conv hA) hp_mem).mp
      hp_inf (T y) ⟨y, hy, rfl⟩
  have hproj : T (weightedProj C A u) = p := by
    rw [weightedProj_eq_choose hC_ne hC_closed hC_conv hA]
    exact T.apply_symm_apply _
  rw [← inner_sqrtCLE hA, map_sub, map_sub, hproj]
  exact hvi

/-- Minimum-distance optimality of `weightedProj`: for all `y ∈ C`,
`‖u - Π_C^A(u)‖_A^2 ≤ ‖u - y‖_A^2`. -/
theorem weightedNormSq_sub_weightedProj_le {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hA : A.PosDef)
    (u : EuclideanSpace ℝ ι) {y : EuclideanSpace ℝ ι} (hy : y ∈ C) :
    weightedNormSq A (u - weightedProj C A u) ≤ weightedNormSq A (u - y) := by
  set w := weightedProj C A u
  have hvi : weightedInner A (u - w) (y - w) ≤ 0 :=
    inner_sub_weightedProj_le_zero hC_ne hC_closed hC_conv hA u hy
  have hSym : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hid :
      weightedNormSq A (u - y) =
        weightedNormSq A (u - w) + weightedNormSq A (w - y) -
          2 * weightedInner A (u - w) (y - w) := by
    have hvec : u - y = (u - w) - (y - w) := by abel
    rw [hvec, weightedNormSq_sub_eq hSym, ← neg_sub w y, weightedNormSq_neg]
    ring
  have hnn : 0 ≤ weightedNormSq A (w - y) := weightedNormSq_nonneg hA.posSemidef _
  linarith

/-- Obtuse-angle variational characterization of `weightedProj`:
`w = Π_C^A(u)` if and only if `w ∈ C` and `⟪u - w, y - w⟫_A ≤ 0` for all `y ∈ C`. -/
theorem eq_weightedProj_iff {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hA : A.PosDef)
    {u w : EuclideanSpace ℝ ι} :
    w = weightedProj C A u ↔ w ∈ C ∧ ∀ y ∈ C, weightedInner A (u - w) (y - w) ≤ 0 := by
  refine ⟨?_, fun ⟨hw, hle⟩ ↦ ?_⟩
  · rintro rfl
    exact ⟨weightedProj_mem hC_ne hC_closed hC_conv hA u,
      fun y hy ↦ inner_sub_weightedProj_le_zero hC_ne hC_closed hC_conv hA u hy⟩
  · set q := weightedProj C A u
    have h₁ : weightedInner A (u - w) (q - w) ≤ 0 :=
      hle q (weightedProj_mem hC_ne hC_closed hC_conv hA u)
    have h₂ : weightedInner A (u - q) (w - q) ≤ 0 :=
      inner_sub_weightedProj_le_zero hC_ne hC_closed hC_conv hA u hw
    have hsub : (u - q) - (u - w) = w - q := by abel
    have hneg : q - w = -(w - q) := by abel
    rw [hneg, weightedInner_neg_right] at h₁
    have hself : weightedNormSq A (w - q) ≤ 0 := by
      calc weightedNormSq A (w - q)
          = weightedInner A (w - q) (w - q) := rfl
        _ = weightedInner A ((u - q) - (u - w)) (w - q) := by rw [hsub]
        _ = weightedInner A (u - q) (w - q) - weightedInner A (u - w) (w - q) :=
            weightedInner_sub_left A _ _ _
        _ ≤ 0 := by linarith
    by_contra hne
    have hpos := weightedNormSq_pos hA (sub_ne_zero.mpr hne)
    linarith

/-- Pythagorean inequality for `weightedProj`: for any `y ∈ C`,
`‖Π_C^A(u) - y‖_A^2 + ‖u - Π_C^A(u)‖_A^2 ≤ ‖u - y‖_A^2`. -/
theorem weightedNormSq_weightedProj_sub_add_le {C : Set (EuclideanSpace ℝ ι)}
    {A : Matrix ι ι ℝ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hA : A.PosDef) (u : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ C) :
    weightedNormSq A (weightedProj C A u - y) + weightedNormSq A (u - weightedProj C A u) ≤
      weightedNormSq A (u - y) := by
  set w := weightedProj C A u
  have hobt : weightedInner A (u - w) (y - w) ≤ 0 :=
    ((eq_weightedProj_iff hC_ne hC_closed hC_conv hA).mp rfl).2 y hy
  have hSym : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hid :
      weightedNormSq A (u - y) =
        weightedNormSq A (w - y) + weightedNormSq A (u - w) -
          2 * weightedInner A (u - w) (y - w) := by
    have hvec : u - y = (u - w) - (y - w) := by abel
    rw [hvec, weightedNormSq_sub_eq hSym, ← neg_sub w y, weightedNormSq_neg]
    ring
  linarith

/-- Uniqueness of the `A`-weighted projection minimizer: any `w ∈ C` minimizing `x ↦ ‖u - x‖_A^2`
over `C` equals `weightedProj C A u`. -/
theorem eq_weightedProj_of_isMinOn {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    (hC_ne : C.Nonempty) (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) (hA : A.PosDef)
    {u w : EuclideanSpace ℝ ι} (hw : w ∈ C)
    (hmin : IsMinOn (fun x ↦ weightedNormSq A (u - x)) C w) :
    w = weightedProj C A u := by
  set q := weightedProj C A u
  have hq : q ∈ C := weightedProj_mem hC_ne hC_closed hC_conv hA u
  have hle₁ : weightedNormSq A (u - w) ≤ weightedNormSq A (u - q) := hmin hq
  have hle₂ : weightedNormSq A (q - w) + weightedNormSq A (u - q) ≤
      weightedNormSq A (u - w) :=
    weightedNormSq_weightedProj_sub_add_le hC_ne hC_closed hC_conv hA u hw
  have hnonpos : weightedNormSq A (q - w) ≤ 0 := by linarith
  by_contra hne
  have hpos := weightedNormSq_pos hA (sub_ne_zero.mpr (Ne.symm hne))
  linarith

/-- Points in `C` are fixed by `weightedProj C A`, unconditionally. -/
@[simp]
theorem weightedProj_eq_self {C : Set (EuclideanSpace ℝ ι)} {A : Matrix ι ι ℝ}
    {u : EuclideanSpace ℝ ι} (hu : u ∈ C) :
    weightedProj C A u = u := by
  by_cases h : C.Nonempty ∧ IsClosed C ∧ Convex ℝ C ∧ A.PosDef
  · symm
    rw [eq_weightedProj_iff h.1 h.2.1 h.2.2.1 h.2.2.2]
    exact ⟨hu, fun y _ ↦ by simp⟩
  · rw [weightedProj_def, dite_eq_right h]

/-- Non-expansiveness of `weightedProj` in the `A`-weighted norm relative to points `y ∈ C`:
`‖Π_C^A(u) - y‖_A^2 ≤ ‖u - y‖_A^2`. -/
theorem weightedNormSq_weightedProj_sub_le {C : Set (EuclideanSpace ℝ ι)}
    {A : Matrix ι ι ℝ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hA : A.PosDef) (u : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : y ∈ C) :
    weightedNormSq A (weightedProj C A u - y) ≤ weightedNormSq A (u - y) := by
  have hpyth := weightedNormSq_weightedProj_sub_add_le hC_ne hC_closed hC_conv hA u hy
  have hnn : 0 ≤ weightedNormSq A (u - weightedProj C A u) :=
    weightedNormSq_nonneg hA.posSemidef _
  linarith

/-- **Preconditioned gradient one-step inequality**: for a nonempty closed convex set `C`,
positive definite matrix `A`, step size `α > 0`, points `x, y ∈ C`, and gradient vector `g`,
setting `xNext = Π_C^A(x - α A⁻¹ g)` gives
`⟪x - y, g⟫_ℝ ≤ (‖x - y‖_A^2 - ‖xNext - y‖_A^2) / (2 * α) + (α / 2) * ⟪g, A⁻¹ g⟫_ℝ`. -/
theorem weightedProj_preconditioned_grad_step_ineq {C : Set (EuclideanSpace ℝ ι)}
    {A : Matrix ι ι ℝ} (hC_ne : C.Nonempty) (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) (hA : A.PosDef) {α : ℝ} (hα : 0 < α)
    {x y : EuclideanSpace ℝ ι} (hy : y ∈ C) (g : EuclideanSpace ℝ ι) :
    let u := x - α • A⁻¹.toEuclideanLin g
    let xNext := weightedProj C A u
    ⟪x - y, g⟫_ℝ ≤
      (weightedNormSq A (x - y) - weightedNormSq A (xNext - y)) / (2 * α) +
        (α / 2) * ⟪g, A⁻¹.toEuclideanLin g⟫_ℝ := by
  intro u xNext
  have hnonexp : weightedNormSq A (xNext - y) ≤ weightedNormSq A (u - y) :=
    weightedNormSq_weightedProj_sub_le hC_ne hC_closed hC_conv hA u hy
  have hSym : Aᵀ = A := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hdet : IsUnit A.det := IsUnit.mk0 A.det hA.det_pos.ne'
  have hexp :
      weightedNormSq A (u - y) =
        weightedNormSq A (x - y) - 2 * α * ⟪x - y, g⟫_ℝ +
          α ^ 2 * ⟪g, A⁻¹.toEuclideanLin g⟫_ℝ := by
    have hvec : u - y = (x - y) - α • A⁻¹.toEuclideanLin g := by
      simp only [u]
      abel
    rw [hvec, weightedNormSq_sub_eq hSym, weightedInner_smul_right,
      weightedInner_inv_cancel_right hdet, weightedNormSq_smul,
      weightedNormSq_inv_mulVec hdet hSym]
    ring
  have h2α : 0 < 2 * α := by positivity
  have hdiv :
      (weightedNormSq A (x - y) - weightedNormSq A (xNext - y)) / (2 * α) +
          (α / 2) * ⟪g, A⁻¹.toEuclideanLin g⟫_ℝ =
        (weightedNormSq A (x - y) - weightedNormSq A (xNext - y) +
          α ^ 2 * ⟪g, A⁻¹.toEuclideanLin g⟫_ℝ) / (2 * α) := by
    field_simp [hα.ne']
  rw [hdiv, le_div_iff₀ h2α]
  linarith

end WeightedProjection

/-! ### First-order strong convexity characterization and exponential quadratic bound -/

section StrongConvexAndExp

/-- **First-order characterization of strong convexity on a convex set**: if `f : E → ℝ` has
gradient `g x` within a convex set `C` at every `x ∈ C`, then `StrongConvexOn C m f` holds if
and only if `f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ + m / 2 * ‖x₁ - x₂‖ ^ 2 ≤ f x₁` for all `x₁, x₂ ∈ C`. -/
theorem strongConvexOn_iff_hasGradientWithinAt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {C : Set E} (hC : Convex ℝ C)
    {f : E → ℝ} {g : E → E} (hf : ∀ x ∈ C, HasGradientWithinAt f (g x) C x) (m : ℝ) :
    StrongConvexOn C m f ↔
      ∀ x₁ ∈ C, ∀ x₂ ∈ C, f x₂ + ⟪g x₂, x₁ - x₂⟫_ℝ + m / 2 * ‖x₁ - x₂‖ ^ 2 ≤ f x₁ := by
  constructor
  · intro hsc x₁ hx₁ x₂ hx₂
    have h := hsc.add_add_le_of_hasFDerivWithinAt hx₂ hx₁ (hf x₂ hx₂).hasFDerivWithinAt
    simpa [InnerProductSpace.toDual_apply_apply] using h
  · intro hfo
    refine ⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z : E := a • x + b • y
    have hz : z ∈ C := hC hx hy ha hb hab
    have hzx := hfo x hx z hz
    have hzy := hfo y hy z hz
    have hxz : x - z = b • (x - y) := by
      calc
        x - (a • x + b • y) = (a + b) • x - (a • x + b • y) := by rw [hab, one_smul]
        _ = b • (x - y) := by simp only [add_smul, smul_sub]; abel
    have hyz : y - z = (-a) • (x - y) := by
      calc
        y - (a • x + b • y) = (a + b) • y - (a • x + b • y) := by rw [hab, one_smul]
        _ = (-a) • (x - y) := by simp only [add_smul, smul_sub, neg_smul]; abel
    have hlin : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
      rw [hxz, hyz, real_inner_smul_right, real_inner_smul_right]
      ring
    have hquad : a * (m / 2 * ‖x - z‖ ^ 2) + b * (m / 2 * ‖y - z‖ ^ 2) =
        m / 2 * a * b * ‖x - y‖ ^ 2 := by
      rw [hxz, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hb, norm_neg,
        Real.norm_of_nonneg ha]
      have hab' : a * b ^ 2 + b * a ^ 2 = a * b := by
        calc
          a * b ^ 2 + b * a ^ 2 = a * b * (a + b) := by ring
          _ = a * b * 1 := by rw [hab]
          _ = a * b := mul_one _
      calc
        a * (m / 2 * (b * ‖x - y‖) ^ 2) + b * (m / 2 * (a * ‖x - y‖) ^ 2)
            = m / 2 * (a * b ^ 2 + b * a ^ 2) * ‖x - y‖ ^ 2 := by ring
        _ = m / 2 * (a * b) * ‖x - y‖ ^ 2 := by rw [hab']
        _ = m / 2 * a * b * ‖x - y‖ ^ 2 := by ring
    have hmul1 := mul_le_mul_of_nonneg_left hzx ha
    have hmul2 := mul_le_mul_of_nonneg_left hzy hb
    have hfz : a * f z + b * f z = f z := by
      calc
        a * f z + b * f z = (a + b) * f z := by ring
        _ = 1 * f z := by rw [hab]
        _ = f z := one_mul _
    simp only [smul_eq_mul]
    linarith

/-- **Quadratic-exponential upper bound**: for every real `z ≥ -1 / 2`,
`Real.exp (z - z ^ 2) ≤ 1 + z`. -/
theorem exp_sub_sq_le_one_add {z : ℝ} (hz : -1 / 2 ≤ z) :
    Real.exp (z - z ^ 2) ≤ 1 + z := by
  rcases lt_trichotomy z 0 with hz_neg | rfl | hz_pos
  · have h1z_pos : 0 < 1 + z := by linarith
    rw [← Real.le_log_iff_exp_le h1z_pos]
    let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2)
    let φ' : ℝ → ℝ := fun t ↦ t * (1 + 2 * t) / (1 + t)
    have hderiv : ∀ t ∈ Set.Icc z 0, HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht1 : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
        (Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id t).const_add (1 : ℝ))
      have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t ^ (2 - 1) * 1) t :=
        (hasDerivAt_id t).sub ((hasDerivAt_id t).pow 2)
      convert hlog.sub hpoly using 1
      dsimp only [φ']
      field_simp [ht1]
      ring
    have hcont : ContinuousOn φ (Set.Icc z 0) :=
      fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hz_neg hcont
      (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩)
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, zero_sub, zero_sub, eq_div_iff (neg_ne_zero.mpr hz_neg.ne)] at hslope
    have hφ'_nonpos : φ' θ ≤ 0 := by
      have h1 : 0 ≤ 1 + 2 * θ := by linarith [hθ.1]
      have h2 : 0 < 1 + θ := by linarith [hθ.1]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hθ.2.le h1) h2.le
    have hneg_pos : 0 < -z := neg_pos.mpr hz_neg
    have hneg_φ : -φ z ≤ 0 := hslope ▸ mul_nonpos_of_nonpos_of_nonneg hφ'_nonpos hneg_pos.le
    dsimp only [φ] at hneg_φ
    linarith
  · norm_num
  · have h1z_pos : 0 < 1 + z := by linarith
    rw [← Real.le_log_iff_exp_le h1z_pos]
    let φ : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2)
    let φ' : ℝ → ℝ := fun t ↦ t * (1 + 2 * t) / (1 + t)
    have hderiv : ∀ t ∈ Set.Icc 0 z, HasDerivAt φ (φ' t) t := by
      intro t ht
      have ht1 : (1 : ℝ) + t ≠ 0 := by linarith [ht.1]
      have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) ((1 + t)⁻¹ * 1) t :=
        (Real.hasDerivAt_log ht1).comp t ((hasDerivAt_id t).const_add (1 : ℝ))
      have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t ^ (2 - 1) * 1) t :=
        (hasDerivAt_id t).sub ((hasDerivAt_id t).pow 2)
      convert hlog.sub hpoly using 1
      dsimp only [φ']
      field_simp [ht1]
      ring
    have hcont : ContinuousOn φ (Set.Icc 0 z) :=
      fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    obtain ⟨θ, hθ, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hz_pos hcont
      (fun t ht ↦ hderiv t ⟨ht.1.le, ht.2.le⟩)
    have hφ0 : φ 0 = 0 := by simp [φ]
    rw [hφ0, sub_zero, sub_zero, eq_div_iff hz_pos.ne'] at hslope
    have hφ'_nonneg : 0 ≤ φ' θ := by
      have h1 : 0 < θ := hθ.1
      positivity
    have hφ_nonneg : 0 ≤ φ z := hslope ▸ mul_nonneg hφ'_nonneg hz_pos.le
    dsimp only [φ] at hφ_nonneg
    linarith

end StrongConvexAndExp

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` with the non-diagonal positive definite
matrix `A = [[2, 1], [1, 2]]` and unit-ball feasible set `C = Metric.closedBall 0 1`, verifying
`weightedProj_preconditioned_grad_step_ineq` and `weightedProj_mem`. -/
private theorem weightedProj_finTwo_nonDiag_witness :
    let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
    let y : EuclideanSpace ℝ (Fin 2) := 0
    let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let xNext := weightedProj C A (x - (1 : ℝ) • A⁻¹.toEuclideanLin g)
    A.PosDef ∧ xNext ∈ C ∧
      ⟪x - y, g⟫_ℝ ≤
        (weightedNormSq A (x - y) - weightedNormSq A (xNext - y)) / (2 * 1) +
          (1 / 2) * ⟪g, A⁻¹.toEuclideanLin g⟫_ℝ := by
  let C : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 / 2 : ℝ)
  let y : EuclideanSpace ℝ (Fin 2) := 0
  let g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have hA : A.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [A]
    · simp only [A, star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply]
      norm_num
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext fun i ↦ by fin_cases i <;> tauto)
      rcases hne with h0 | h1
      · have : 0 < v 0 ^ 2 := sq_pos_of_ne_zero h0
        nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
      · have : 0 < v 1 ^ 2 := sq_pos_of_ne_zero h1
        nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]
  have hmem := weightedProj_mem ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isClosed_closedBall (convex_closedBall 0 1) hA
    (x - (1 : ℝ) • A⁻¹.toEuclideanLin g)
  have hineq := weightedProj_preconditioned_grad_step_ineq
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
    Metric.isClosed_closedBall (convex_closedBall 0 1) hA zero_lt_one
    (x := x) (Metric.mem_closedBall_self zero_le_one : y ∈ C) g
  exact ⟨hA, hmem, hineq⟩

/-- Sharpness witness: dropping convexity of `C` breaks weighted projection non-expansiveness even
for `A = 1` on `EuclideanSpace ℝ (Fin 2)` (`C = {(-1, 0), (1, 0)}`, `u = (1/2, 0)`, `y = (-1, 0)`).
-/
theorem exists_not_weightedProj_nonexpansive_of_nonconvex :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let C : Set (EuclideanSpace ℝ (Fin 2)) := {-e₀, e₀}
    let u : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
    let y : EuclideanSpace ℝ (Fin 2) := -e₀
    e₀ ∈ C ∧ y ∈ C ∧ IsMinOn (fun z ↦ weightedNormSq 1 (u - z)) C e₀ ∧
      weightedNormSq 1 (u - y) < weightedNormSq 1 (e₀ - y) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let C : Set (EuclideanSpace ℝ (Fin 2)) := {-e₀, e₀}
  let u : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
  let y : EuclideanSpace ℝ (Fin 2) := -e₀
  have he0_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hmin : IsMinOn (fun z ↦ weightedNormSq 1 (u - z)) C e₀ := by
    intro z hz
    simp only [weightedNormSq_one]
    have hue0 : u - e₀ = (-1 / 2 : ℝ) • e₀ := by
      simp only [u]
      module
    have hnorm1 : ‖u - e₀‖ ^ 2 = (1 / 4 : ℝ) := by
      rw [hue0, norm_smul, he0_norm]
      norm_num
    rcases hz with rfl | rfl
    · have huy : u - -e₀ = (3 / 2 : ℝ) • e₀ := by
        simp only [u]
        module
      have hnorm2 : ‖u - -e₀‖ ^ 2 = (9 / 4 : ℝ) := by
        rw [huy, norm_smul, he0_norm]
        norm_num
      change ‖u - e₀‖ ^ 2 ≤ ‖u - -e₀‖ ^ 2
      rw [hnorm1, hnorm2]
      norm_num
    · exact le_rfl
  have hlt : weightedNormSq 1 (u - y) < weightedNormSq 1 (e₀ - y) := by
    simp only [weightedNormSq_one]
    have huy : u - y = (3 / 2 : ℝ) • e₀ := by
      simp only [u, y]
      module
    have hey : e₀ - y = (2 : ℝ) • e₀ := by
      simp only [y]
      module
    rw [huy, hey, norm_smul, norm_smul, he0_norm]
    norm_num
  exact ⟨Set.mem_insert_of_mem _ rfl, Set.mem_insert _ _, hmin, hlt⟩

/-- Sharpness witness: dropping positive definiteness of `A` breaks `weightedNormSq_nonneg` and
the weighted projection inequality for the indefinite diagonal matrix `diag(1, -1)`. -/
theorem exists_not_weightedProj_nonexpansive_of_not_posDef :
    let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
    let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    ¬ A.PosDef ∧ weightedNormSq A x < 0 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, -1]
  let x : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hwx : weightedNormSq A x = -1 := by
    rw [weightedNormSq_diagonal, Fin.sum_univ_two]
    norm_num [A, x]
  refine ⟨fun hA ↦ ?_, by linarith⟩
  have hpos := weightedNormSq_pos hA (x := x) (by simp [x])
  linarith

/-- Sharpness witness: `exp_sub_sq_le_one_add` fails below `z = -1 / 2` (at `z = -1`,
`Real.exp (-1 - (-1) ^ 2) = Real.exp (-2) > 0 = 1 + (-1)`). -/
theorem exists_not_exp_sub_sq_le_one_add_of_lt_neg_half :
    ¬ (Real.exp ((-1 : ℝ) - (-1 : ℝ) ^ 2) ≤ 1 + (-1 : ℝ)) := by
  have hexp : 0 < Real.exp ((-1 : ℝ) - (-1 : ℝ) ^ 2) := Real.exp_pos _
  linarith

end Witnesses

end PaperLib.Optimization
